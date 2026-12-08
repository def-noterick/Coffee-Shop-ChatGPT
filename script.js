"use strict";

/* ============================================================
   SECTION A: PRNG AND PROBABILITY DISTRIBUTIONS
   ============================================================ */

/*
    Mulberry32 seeded pseudo-random number generator.

    The generator is deterministic:
    the same seed produces the same sequence of random numbers.

    Seed zero is supported.
*/

function createPRNG(seed) {
    let state = seed >>> 0;

    return function random() {
        state += 0x6D2B79F5;

        let t = state;
        t = Math.imul(t ^ (t >>> 15), t | 1);
        t ^= t + Math.imul(t ^ (t >>> 7), t | 61);

        return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
}


/*
    Generate a random time using the selected distribution.

    Exponential:
        X = -mean * ln(1 - U)

    Uniform:
        X ~ U(0.5 * mean, 1.5 * mean)

    Normal:
        Mean = mean
        Standard deviation = 0.25 * mean
        Box-Muller transformation
        Reject non-positive samples.
*/

function sampleTime(random, distribution, mean) {
    if (distribution === "exponential") {
        const u = random();
        return -mean * Math.log(1 - u);
    }

    if (distribution === "uniform") {
        return mean * (0.5 + random());
    }

    if (distribution === "normal") {
        let u1;
        let u2;
        let value;

        do {
            u1 = random();
            u2 = random();

            // Avoid log(0).
            if (u1 === 0) {
                continue;
            }

            const z = Math.sqrt(-2 * Math.log(u1)) *
                      Math.cos(2 * Math.PI * u2);

            value = mean + (0.25 * mean * z);

        } while (value <= 0 || !Number.isFinite(value));

        return value;
    }

    throw new Error("Unknown probability distribution.");
}


/* ============================================================
   SECTION B: FUTURE EVENT LIST (MIN-HEAP)
   ============================================================ */

/*
    The Future Event List is implemented as a binary min-heap.

    Ordering:
        1. Lowest event time first.
        2. Lowest sequence ID first when times are equal.

    This makes simultaneous event processing deterministic.
*/

class FutureEventList {
    constructor() {
        this.heap = [];
    }

    size() {
        return this.heap.length;
    }

    isEmpty() {
        return this.heap.length === 0;
    }

    compare(a, b) {
        if (a.time !== b.time) {
            return a.time - b.time;
        }

        return a.sequence - b.sequence;
    }

    swap(i, j) {
        const temp = this.heap[i];
        this.heap[i] = this.heap[j];
        this.heap[j] = temp;
    }

    push(event) {
        this.heap.push(event);
        this.bubbleUp(this.heap.length - 1);
    }

    bubbleUp(index) {
        while (index > 0) {
            const parent = Math.floor((index - 1) / 2);

            if (this.compare(
                this.heap[index],
                this.heap[parent]
            ) >= 0) {
                break;
            }

            this.swap(index, parent);
            index = parent;
        }
    }

    pop() {
        if (this.isEmpty()) {
            return null;
        }

        const minimum = this.heap[0];
        const last = this.heap.pop();

        if (!this.isEmpty()) {
            this.heap[0] = last;
            this.sinkDown(0);
        }

        return minimum;
    }

    sinkDown(index) {
        const length = this.heap.length;

        while (true) {
            let smallest = index;
            const left = 2 * index + 1;
            const right = 2 * index + 2;

            if (
                left < length &&
                this.compare(
                    this.heap[left],
                    this.heap[smallest]
                ) < 0
            ) {
                smallest = left;
            }

            if (
                right < length &&
                this.compare(
                    this.heap[right],
                    this.heap[smallest]
                ) < 0
            ) {
                smallest = right;
            }

            if (smallest === index) {
                break;
            }

            this.swap(index, smallest);
            index = smallest;
        }
    }

    /*
        Used to change the initially scheduled END_SIMULATION
        event when the maximum-arrivals limit is reached.

        Rebuilding the heap restores the correct ordering.
    */

    updateEventTime(sequence, newTime) {
        const event = this.heap.find(
            item => item.sequence === sequence
        );

        if (!event) {
            return false;
        }

        event.time = newTime;

        this.heap.sort((a, b) => this.compare(a, b));

        // Rebuild the heap from the sorted events.
        const events = [...this.heap];
        this.heap = [];

        for (const item of events) {
            this.push(item);
        }

        return true;
    }

    getSortedEvents() {
        return [...this.heap].sort(
            (a, b) => this.compare(a, b)
        );
    }
}


/* ============================================================
   SECTION C: SIMULATION ENGINE
   ============================================================ */

/*
    The simulation engine is independent of the DOM.

    Responsibilities:
        - Simulation state
        - Customer management
        - Event scheduling
        - Event processing
        - Server management
        - Statistics collection

    Event types:
        ARRIVAL
        DEPARTURE
        END_SIMULATION
*/

class CoffeeShopSimulation {

    constructor(config) {
        this.lambda = config.lambda;
        this.mu = config.mu;
        this.serverCount = config.servers;
        this.distribution = config.distribution;

        this.limitType = config.limitType;
        this.limitValue = config.limitValue;

        this.random = createPRNG(config.seed);

        // Simulation clock.
        this.clock = 0;

        // Event management.
        this.fel = new FutureEventList();
        this.nextSequence = 0;
        this.endEventSequence = null;

        // Customer management.
        this.nextCustomerID = 1;
        this.arrivals = 0;
        this.served = 0;

        // Shared FIFO queue.
        this.queue = [];

        // Identical baristas.
        this.servers = [];

        for (let i = 0; i < this.serverCount; i++) {
            this.servers.push({
                id: i + 1,
                customer: null,
                busySince: null,
                totalBusyTime: 0
            });
        }

        // Customer statistics.
        this.waitTimes = [];
        this.systemTimes = [];

        // Queue statistics.
        this.maxQueueLength = 0;

        // Event history.
        this.trace = [];
        this.traceLimit = 2000;
        this.traceTruncated = false;

        // Queue length observations.
        this.queueHistory = [
            { time: 0, length: 0 }
        ];

        this.ended = false;
        this.initialized = false;

        this.lastEvent = null;
        this.lastEventDescription = "Waiting for simulation...";
    }


    /* --------------------------------------------------------
       EVENT SCHEDULING
    -------------------------------------------------------- */

    scheduleEvent(time, type, customerID = null, serverID = null) {

        const event = {
            time: time,
            type: type,
            customerID: customerID,
            serverID: serverID,
            sequence: this.nextSequence++
        };

        this.fel.push(event);

        return event.sequence;
    }


    /*
        Initialize the simulation.

        At t = 0:
            - Schedule the first arrival.
            - Schedule END_SIMULATION.

        For maximum-arrivals mode, the end event initially
        has an infinite time and is moved to the time of
        the final permitted arrival.
    */

    initialize() {
        if (this.initialized) {
            return;
        }

        this.initialized = true;

        const firstArrivalTime = sampleTime(
            this.random,
            this.distribution,
            1 / this.lambda
        );

        this.scheduleEvent(
            firstArrivalTime,
            "ARRIVAL"
        );

        let endTime;

        if (this.limitType === "time") {
            endTime = this.limitValue;
        } else {
            endTime = this.limitValue === 0
                ? 0
                : Infinity;
        }

        this.endEventSequence = this.scheduleEvent(
            endTime,
            "END_SIMULATION"
        );

        this.lastEventDescription = "Simulation initialized.";
    }


    /* --------------------------------------------------------
       SERVER MANAGEMENT
    -------------------------------------------------------- */

    findFreeServer() {
        return this.servers.find(
            server => server.customer === null
        ) || null;
    }


    startService(server, customer) {

        customer.serviceStart = this.clock;

        customer.waitTime =
            customer.serviceStart - customer.arrivalTime;

        this.waitTimes.push(customer.waitTime);

        server.customer = customer;
        server.busySince = this.clock;

        const serviceDuration = sampleTime(
            this.random,
            this.distribution,
            1 / this.mu
        );

        this.scheduleEvent(
            this.clock + serviceDuration,
            "DEPARTURE",
            customer.id,
            server.id
        );
    }


    /* --------------------------------------------------------
       ARRIVAL HANDLER
    -------------------------------------------------------- */

    handleArrival(event) {

        const customer = {
            id: this.nextCustomerID++,
            arrivalTime: this.clock,
            serviceStart: null,
            departureTime: null,
            waitTime: null
        };

        event.customerID = customer.id;

        this.arrivals++;

        // Try to schedule the next customer arrival.
        if (
            this.limitType !== "arrivals" ||
            this.arrivals < this.limitValue
        ) {
            const interArrivalTime = sampleTime(
                this.random,
                this.distribution,
                1 / this.lambda
            );

            this.scheduleEvent(
                this.clock + interArrivalTime,
                "ARRIVAL"
            );
        }

        /*
            When the maximum number of arrivals has been
            reached, move END_SIMULATION to the current time.

            The end event retains its original sequence ID,
            ensuring deterministic tie-breaking.
        */

        if (
            this.limitType === "arrivals" &&
            this.arrivals === this.limitValue
        ) {
            this.fel.updateEventTime(
                this.endEventSequence,
                this.clock
            );
        }

        const freeServer = this.findFreeServer();

        if (freeServer !== null) {

            this.startService(freeServer, customer);

            this.lastEventDescription =
                `Customer #${customer.id} arrived and started service ` +
                `at Barista #${freeServer.id}.`;

        } else {

            this.queue.push(customer);

            this.lastEventDescription =
                `Customer #${customer.id} arrived and joined the queue.`;

            this.maxQueueLength = Math.max(
                this.maxQueueLength,
                this.queue.length
            );
        }
    }


    /* --------------------------------------------------------
       DEPARTURE HANDLER
    -------------------------------------------------------- */

    handleDeparture(event) {

        const server = this.servers.find(
            item => item.id === event.serverID
        );

        if (!server || !server.customer) {
            throw new Error("Invalid departure event.");
        }

        const customer = server.customer;

        customer.departureTime = this.clock;

        const systemTime =
            customer.departureTime - customer.arrivalTime;

        this.systemTimes.push(systemTime);

        this.served++;

        server.totalBusyTime +=
            this.clock - server.busySince;

        server.customer = null;
        server.busySince = null;

        this.lastEventDescription =
            `Customer #${customer.id} completed service at ` +
            `Barista #${server.id}.`;

        /*
            Immediately assign the next waiting customer
            to the newly available server.
        */

        if (this.queue.length > 0) {

            const nextCustomer = this.queue.shift();

            this.startService(server, nextCustomer);

            this.lastEventDescription +=
                ` Customer #${nextCustomer.id} started service.`;
        }
    }


    /* --------------------------------------------------------
       END SIMULATION HANDLER
    -------------------------------------------------------- */

    handleEndSimulation() {

        this.ended = true;

        this.lastEventDescription =
            "END_SIMULATION: Simulation terminated.";

        // No waiting or in-service customers count as served.
    }


    /* --------------------------------------------------------
       EVENT PROCESSING
    -------------------------------------------------------- */

    step() {

        if (this.ended) {
            return null;
        }

        if (!this.initialized) {
            this.initialize();
        }

        const event = this.fel.pop();

        if (!event) {
            this.ended = true;
            return null;
        }

        this.clock = event.time;

        this.lastEvent = event;

        switch (event.type) {

            case "ARRIVAL":
                this.handleArrival(event);
                break;

            case "DEPARTURE":
                this.handleDeparture(event);
                break;

            case "END_SIMULATION":
                this.handleEndSimulation();
                break;

            default:
                throw new Error(
                    "Unknown event type: " + event.type
                );
        }

        // Record queue length after the event.
        this.queueHistory.push({
            time: this.clock,
            length: this.queue.length
        });

        this.recordTrace(event);

        return event;
    }


    /*
        Process every remaining event until END_SIMULATION.

        Used by Full Simulation Mode.
    */

    runToCompletion() {

        if (!this.initialized) {
            this.initialize();
        }

        while (!this.ended) {
            this.step();
        }

        return this.getStatistics();
    }


    /* --------------------------------------------------------
       EVENT TRACE
    -------------------------------------------------------- */

    getServerStatus() {
        const busy = this.servers.filter(
            server => server.customer !== null
        ).length;

        return `${busy}/${this.serverCount} busy`;
    }


    getFELSnapshot() {
        return this.fel.getSortedEvents().map(event => {
            const customer = event.customerID === null
                ? "-"
                : `#${event.customerID}`;

            const server = event.serverID === null
                ? ""
                : `, S${event.serverID}`;

            const time = Number.isFinite(event.time)
                ? event.time.toFixed(4)
                : "∞";

            return `${event.type} ${customer}${server} @ ${time}`;
        }).join(" | ");
    }


    recordTrace(event) {

        if (this.trace.length >= this.traceLimit) {
            this.traceTruncated = true;
            return;
        }

        const snapshot = this.getFELSnapshot();

        this.trace.push({
            time: this.clock,
            type: event.type,
            customerID: event.customerID,
            queueLength: this.queue.length,
            serverStatus: this.getServerStatus(),
            felSnapshot: snapshot
        });
    }


    /* --------------------------------------------------------
       STATISTICS
    -------------------------------------------------------- */

    calculateAverage(values) {

        if (values.length === 0) {
            return null;
        }

        const sum = values.reduce(
            (total, value) => total + value,
            0
        );

        return sum / values.length;
    }


    /*
        Include ongoing service up to the final simulation clock.

        This is important because customers who have not completed
        service still consume server capacity.
    */

    getServerBusyTimes() {

        return this.servers.map(server => {

            let busyTime = server.totalBusyTime;

            if (
                server.customer !== null &&
                server.busySince !== null
            ) {
                busyTime += this.clock - server.busySince;
            }

            return busyTime;
        });
    }


    getStatistics() {

        const averageWait = this.calculateAverage(
            this.waitTimes
        );

        const averageSystem = this.calculateAverage(
            this.systemTimes
        );

        const busyTimes = this.getServerBusyTimes();

        const totalBusyTime = busyTimes.reduce(
            (sum, value) => sum + value,
            0
        );

        const totalCapacityTime =
            this.serverCount * this.clock;

        const utilization = totalCapacityTime > 0
            ? totalBusyTime / totalCapacityTime
            : 0;

        const serverUtilization = busyTimes.map(
            busyTime => this.clock > 0
                ? busyTime / this.clock
                : 0
        );

        return {
            clock: this.clock,
            arrivals: this.arrivals,
            served: this.served,
            waiting: this.queue.length,
            inService: this.servers.filter(
                server => server.customer !== null
            ).length,

            averageWait: averageWait,
            averageSystem: averageSystem,

            maxQueueLength: this.maxQueueLength,

            totalBusyTime: totalBusyTime,
            totalCapacityTime: totalCapacityTime,

            utilization: utilization,
            serverUtilization: serverUtilization,

            busyTimes: busyTimes
        };
    }


    /* --------------------------------------------------------
       THEORETICAL M/M/C CALCULATIONS (ERLANG C)
    -------------------------------------------------------- */

    getTheoreticalStatistics() {

        if (
            this.distribution !== "exponential" ||
            this.lambda / (this.serverCount * this.mu) >= 1
        ) {
            return null;
        }

        const lambda = this.lambda;
        const mu = this.mu;
        const c = this.serverCount;

        const a = lambda / mu;
        const rho = lambda / (c * mu);

        /*
            P0 = 1 / [
                sum(k=0 to c-1) a^k/k!
                + a^c/(c! * (1-rho))
            ]
        */

        let sum = 0;
        let factorial = 1;
        let power = 1;

        for (let k = 0; k < c; k++) {

            if (k > 0) {
                factorial *= k;
                power *= a;
            }

            sum += power / factorial;
        }

        const factorialC = factorial * c;
        const powerC = power * a;

        const lastTerm =
            powerC / (factorialC * (1 - rho));

        const p0 = 1 / (sum + lastTerm);

        /*
            Erlang C probability of waiting:

            Pw = [a^c / (c! * (1-rho))] * P0
        */

        const probabilityWait = lastTerm * p0;

        /*
            Wq = Pw / (c*mu - lambda)

            W = Wq + 1/mu
        */

        const theoreticalWait =
            probabilityWait / (c * mu - lambda);

        const theoreticalSystem =
            theoreticalWait + (1 / mu);

        return {
            rho: rho,
            p0: p0,
            probabilityWait: probabilityWait,
            averageWait: theoreticalWait,
            averageSystem: theoreticalSystem
        };
    }
}


/* ============================================================
   SECTION D: DOM AND RENDERING
   ============================================================ */


/* ------------------------------------------------------------
   DOM REFERENCES
------------------------------------------------------------ */

const $ = id => document.getElementById(id);

const elements = {
    arrivalRate: $("arrivalRate"),
    serviceRate: $("serviceRate"),
    servers: $("servers"),
    distribution: $("distribution"),
    limitType: $("limitType"),
    limitValue: $("limitValue"),
    seed: $("seed"),
    mode: $("mode"),
    speed: $("speed"),

    runBtn: $("runBtn"),
    stepBtn: $("stepBtn"),
    resetBtn: $("resetBtn"),
    downloadBtn: $("downloadBtn"),

    rhoValue: $("rhoValue"),
    rhoStatus: $("rhoStatus"),
    stabilityWarning: $("stabilityWarning"),
    validationError: $("validationError"),

    clock: $("clock"),
    arrived: $("arrived"),
    served: $("served"),
    waiting: $("waiting"),

    queueCount: $("queueCount"),
    busyCount: $("busyCount"),
    exitCount: $("exitCount"),

    doorCustomers: $("doorCustomers"),
    queueVisual: $("queueVisual"),
    stations: $("stations"),

    eventDescription: $("eventDescription"),
    eventTime: $("eventTime"),
    simulationStatus: $("simulationStatus"),

    felBody: $("felBody"),
    traceBody: $("traceBody"),
    traceNotice: $("traceNotice"),

    metricServed: $("metricServed"),
    metricWait: $("metricWait"),
    metricSystem: $("metricSystem"),
    metricMaxQueue: $("metricMaxQueue"),
    metricUtil: $("metricUtil"),

    theoryPanel: $("theoryPanel"),
    theoryWait: $("theoryWait"),
    theorySystem: $("theorySystem"),
    theoryWaitDiff: $("theoryWaitDiff"),
    theorySystemDiff: $("theorySystemDiff"),

    speedValue: $("speedValue"),
    limitLabel: $("limitLabel"),
    limitHelp: $("limitHelp")
};


/* ------------------------------------------------------------
   APPLICATION STATE
------------------------------------------------------------ */

let simulation = null;

let queueChart = null;
let utilizationChart = null;

let animationTimer = null;
let isAnimating = false;

let lastHighlightedSequence = null;


/* ------------------------------------------------------------
   CONFIGURATION
------------------------------------------------------------ */

function readConfiguration() {

    return {
        lambda: Number(elements.arrivalRate.value),
        mu: Number(elements.serviceRate.value),
        servers: Number(elements.servers.value),

        distribution: elements.distribution.value,

        limitType: elements.limitType.value,
        limitValue: Number(elements.limitValue.value),

        seed: Number(elements.seed.value)
    };
}


function validateConfiguration(config) {

    if (
        !Number.isFinite(config.lambda) ||
        config.lambda <= 0
    ) {
        return "Arrival rate λ must be a positive number.";
    }

    if (
        !Number.isFinite(config.mu) ||
        config.mu <= 0
    ) {
        return "Service rate μ must be a positive number.";
    }

    if (
        !Number.isInteger(config.servers) ||
        config.servers < 1 ||
        config.servers > 10
    ) {
        return "Number of baristas must be an integer between 1 and 10.";
    }

    if (
        !Number.isFinite(config.limitValue) ||
        config.limitValue < 0
    ) {
        return "Simulation limit must be a non-negative number.";
    }

    if (
        config.limitType === "arrivals" &&
        !Number.isInteger(config.limitValue)
    ) {
        return "Maximum arrivals must be a whole number.";
    }

    if (
        !Number.isInteger(config.seed) ||
        !Number.isSafeInteger(config.seed)
    ) {
        return "Random seed must be a valid integer.";
    }

    if (
        !["exponential", "uniform", "normal"].includes(
            config.distribution
        )
    ) {
        return "Please select a valid distribution.";
    }

    if (
        !["time", "arrivals"].includes(config.limitType)
    ) {
        return "Please select a valid simulation limit.";
    }

    return null;
}


/* ------------------------------------------------------------
   TRAFFIC INTENSITY
------------------------------------------------------------ */

function updateTrafficIntensity() {

    const lambda = Number(elements.arrivalRate.value);
    const mu = Number(elements.serviceRate.value);
    const c = Number(elements.servers.value);

    if (
        !Number.isFinite(lambda) ||
        !Number.isFinite(mu) ||
        !Number.isInteger(c) ||
        lambda <= 0 ||
        mu <= 0 ||
        c < 1 ||
        c > 10
    ) {
        elements.rhoValue.textContent = "—";
        elements.rhoStatus.textContent = "Invalid parameters";
        elements.stabilityWarning.classList.add("hidden");
        return;
    }

    const rho = lambda / (c * mu);

    elements.rhoValue.textContent = rho.toFixed(4);

    if (rho >= 1) {

        elements.rhoStatus.textContent = "Unstable system";
        elements.rhoStatus.classList.add("unstable");

        elements.stabilityWarning.classList.remove("hidden");

    } else {

        elements.rhoStatus.textContent = "Stable system";
        elements.rhoStatus.classList.remove("unstable");

        elements.stabilityWarning.classList.add("hidden");
    }
}


/* ------------------------------------------------------------
   SIMULATION INITIALIZATION
------------------------------------------------------------ */

function createSimulation() {

    const config = readConfiguration();

    const error = validateConfiguration(config);

    if (error) {
        showError(error);
        return false;
    }

    clearAnimation();

    simulation = new CoffeeShopSimulation(config);

    simulation.initialize();

    lastHighlightedSequence = null;

    clearError();

    renderAll();

    return true;
}


function ensureSimulation() {

    if (simulation) {
        return true;
    }

    return createSimulation();
}


/* ------------------------------------------------------------
   ERROR HANDLING
------------------------------------------------------------ */

function showError(message) {
    elements.validationError.textContent = message;
    elements.validationError.classList.add("visible");
}


function clearError() {
    elements.validationError.textContent = "";
    elements.validationError.classList.remove("visible");
}


/* ------------------------------------------------------------
   RESET
------------------------------------------------------------ */

function clearAnimation() {

    if (animationTimer !== null) {
        clearInterval(animationTimer);
        animationTimer = null;
    }

    isAnimating = false;
    elements.runBtn.textContent = "▶ Run";
}


function resetSimulation() {

    clearAnimation();

    simulation = null;

    lastHighlightedSequence = null;

    elements.clock.textContent = "0.00";
    elements.arrived.textContent = "0";
    elements.served.textContent = "0";
    elements.waiting.textContent = "0";

    elements.queueCount.textContent = "0 customers";
    elements.busyCount.textContent = "0 / 0 busy";
    elements.exitCount.textContent = "0";

    elements.eventDescription.textContent =
        "Waiting for simulation...";

    elements.eventTime.textContent = "t = 0.00";

    elements.simulationStatus.textContent = "NOT STARTED";
    elements.simulationStatus.className = "status-badge";

    elements.felBody.innerHTML =
        '<tr><td colspan="6" class="empty-table">No events scheduled.</td></tr>';

    elements.traceBody.innerHTML =
        '<tr><td colspan="6" class="empty-table">Run the simulation to generate an event trace.</td></tr>';

    elements.traceNotice.classList.add("hidden");

    elements.metricServed.textContent = "0";
    elements.metricWait.textContent = "—";
    elements.metricSystem.textContent = "—";
    elements.metricMaxQueue.textContent = "0";
    elements.metricUtil.textContent = "0%";

    elements.theoryPanel.classList.add("hidden");

    elements.downloadBtn.disabled = true;

    elements.doorCustomers.innerHTML = "";

    elements.queueVisual.innerHTML =
        '<span class="empty-message">No customers waiting</span>';

    elements.stations.innerHTML = "";

    elements.runBtn.disabled = false;
    elements.stepBtn.disabled = false;

    destroyCharts();

    if (typeof Chart !== "undefined") {
        initializeCharts();
    }

    updateTrafficIntensity();

    clearError();
}


/* ============================================================
   SECTION E: VISUALIZATION AND UI RENDERING
   ============================================================ */


/* ------------------------------------------------------------
   GENERAL RENDER FUNCTION
------------------------------------------------------------ */

function renderAll() {

    if (!simulation) {
        return;
    }

    renderClock();
    renderCoffeeShop();
    renderFEL();
    renderCurrentEvent();
    renderTrace();
    renderStatistics();
    renderCharts();
    renderStatus();
}


/* ------------------------------------------------------------
   CLOCK AND COUNTERS
------------------------------------------------------------ */

function renderClock() {

    const s = simulation;

    elements.clock.textContent = s.clock.toFixed(2);

    elements.arrived.textContent = s.arrivals;
    elements.served.textContent = s.served;
    elements.waiting.textContent = s.queue.length;

    elements.queueCount.textContent =
        `${s.queue.length} customers`;

    const busy = s.servers.filter(
        server => server.customer !== null
    ).length;

    elements.busyCount.textContent =
        `${busy} / ${s.serverCount} busy`;

    elements.exitCount.textContent = s.served;
}


/* ------------------------------------------------------------
   COFFEE SHOP FLOOR
------------------------------------------------------------ */

function renderCoffeeShop() {

    const s = simulation;

    // Display the most recent arrival near the entrance.
    elements.doorCustomers.innerHTML = "";

    if (s.arrivals > 0) {

        const recentID = s.arrivals;

        const token = document.createElement("span");

        token.className = "customer";
        token.textContent = recentID;

        elements.doorCustomers.appendChild(token);
    }

    // Waiting customers.
    elements.queueVisual.innerHTML = "";

    if (s.queue.length === 0) {

        elements.queueVisual.innerHTML =
            '<span class="empty-message">No customers waiting</span>';

    } else {

        s.queue.forEach(customer => {

            const token = document.createElement("span");

            token.className = "customer";
            token.textContent = customer.id;
            token.title = `Customer #${customer.id}`;

            elements.queueVisual.appendChild(token);
        });
    }

    // Barista stations.
    elements.stations.innerHTML = "";

    s.servers.forEach(server => {

        const station = document.createElement("div");

        const busy = server.customer !== null;

        station.className = busy
            ? "station busy"
            : "station";

        const icon = document.createElement("div");
        icon.className = "station-icon";
        icon.textContent = busy ? "☕" : "🧑‍🍳";

        const name = document.createElement("strong");
        name.textContent = `BARISTA ${server.id}`;

        const status = document.createElement("span");

        status.textContent = busy
            ? `Serving #${server.customer.id}`
            : "IDLE";

        station.appendChild(icon);
        station.appendChild(name);
        station.appendChild(status);

        elements.stations.appendChild(station);
    });
}


/* ------------------------------------------------------------
   FUTURE EVENT LIST TABLE
------------------------------------------------------------ */

function renderFEL() {

    const events = simulation.fel.getSortedEvents();

    elements.felBody.innerHTML = "";

    if (events.length === 0) {

        elements.felBody.innerHTML =
            '<tr><td colspan="6" class="empty-table">No future events.</td></tr>';

        return;
    }

    events.forEach(event => {

        const row = document.createElement("tr");

        const customerID = event.customerID === null
            ? "—"
            : `#${event.customerID}`;

        const serverID = event.serverID === null
            ? "—"
            : `#${event.serverID}`;

        const eventTime = Number.isFinite(event.time)
            ? event.time.toFixed(4)
            : "∞";

        const cells = [
            event.sequence,
            eventTime,
            event.type,
            customerID,
            serverID,
            "Scheduled"
        ];

        cells.forEach(value => {

            const td = document.createElement("td");

            td.textContent = value;

            row.appendChild(td);
        });

        if (event.sequence === lastHighlightedSequence) {
            row.classList.add("highlight-row");
        }

        elements.felBody.appendChild(row);
    });
}


/* ------------------------------------------------------------
   CURRENT EVENT
------------------------------------------------------------ */

function renderCurrentEvent() {

    elements.eventDescription.textContent =
        simulation.lastEventDescription;

    elements.eventTime.textContent =
        `t = ${simulation.clock.toFixed(4)}`;
}


/* ------------------------------------------------------------
   TRACE TABLE
------------------------------------------------------------ */

function renderTrace() {

    const trace = simulation.trace;

    elements.traceBody.innerHTML = "";

    if (trace.length === 0) {

        elements.traceBody.innerHTML =
            '<tr><td colspan="6" class="empty-table">No events processed yet.</td></tr>';

        return;
    }

    trace.forEach((entry, index) => {

        const row = document.createElement("tr");

        const customerID = entry.customerID === null
            ? "—"
            : `#${entry.customerID}`;

        const cells = [
            entry.time.toFixed(4),
            entry.type,
            customerID,
            entry.queueLength,
            entry.serverStatus
        ];

        cells.forEach(value => {

            const td = document.createElement("td");
            td.textContent = value;

            row.appendChild(td);
        });

        const snapshotCell = document.createElement("td");

        snapshotCell.className = "trace-fel";

        snapshotCell.textContent =
            entry.felSnapshot || "Empty";

        row.appendChild(snapshotCell);

        if (index === trace.length - 1) {
            row.classList.add("highlight-row");
        }

        elements.traceBody.appendChild(row);
    });

    if (simulation.traceTruncated) {

        elements.traceNotice.textContent =
            "Trace limit reached: only the first 2,000 processed events are displayed and exported. The simulation continued to completion and its statistics include all processed events.";

        elements.traceNotice.classList.remove("hidden");

    } else {

        elements.traceNotice.classList.add("hidden");
    }

    elements.downloadBtn.disabled = trace.length === 0;
}


/* ------------------------------------------------------------
   SUMMARY STATISTICS
------------------------------------------------------------ */

function formatMetric(value, decimals = 3) {

    if (value === null || !Number.isFinite(value)) {
        return "—";
    }

    return value.toFixed(decimals);
}


function renderStatistics() {

    const stats = simulation.getStatistics();

    elements.metricServed.textContent =
        stats.served;

    elements.metricWait.textContent =
        formatMetric(stats.averageWait);

    elements.metricSystem.textContent =
        formatMetric(stats.averageSystem);

    elements.metricMaxQueue.textContent =
        stats.maxQueueLength;

    elements.metricUtil.textContent =
        (stats.utilization * 100).toFixed(2) + "%";

    renderTheory(stats);
}


/* ------------------------------------------------------------
   THEORETICAL RESULTS
------------------------------------------------------------ */

function renderTheory(stats) {

    const theory = simulation.getTheoreticalStatistics();

    if (!theory) {
        elements.theoryPanel.classList.add("hidden");
        return;
    }

    elements.theoryPanel.classList.remove("hidden");

    elements.theoryWait.textContent =
        theory.averageWait.toFixed(4) + " min";

    elements.theorySystem.textContent =
        theory.averageSystem.toFixed(4) + " min";

    if (stats.averageWait !== null) {

        const difference =
            stats.averageWait - theory.averageWait;

        elements.theoryWaitDiff.textContent =
            `Simulation difference: ${difference >= 0 ? "+" : ""}` +
            difference.toFixed(4) + " min";

    } else {

        elements.theoryWaitDiff.textContent =
            "No completed service observations.";
    }

    if (stats.averageSystem !== null) {

        const difference =
            stats.averageSystem - theory.averageSystem;

        elements.theorySystemDiff.textContent =
            `Simulation difference: ${difference >= 0 ? "+" : ""}` +
            difference.toFixed(4) + " min";

    } else {

        elements.theorySystemDiff.textContent =
            "No completed service observations.";
    }
}


/* ------------------------------------------------------------
   SIMULATION STATUS
------------------------------------------------------------ */

function renderStatus() {

    if (simulation.ended) {

        elements.simulationStatus.textContent = "COMPLETED";
        elements.simulationStatus.className =
            "status-badge finished";

        elements.runBtn.disabled = true;
        elements.stepBtn.disabled = true;

    } else {

        elements.simulationStatus.textContent =
            isAnimating ? "RUNNING" : "PAUSED";

        elements.simulationStatus.className =
            isAnimating
                ? "status-badge running"
                : "status-badge";

        elements.runBtn.disabled = false;
        elements.stepBtn.disabled = false;
    }
}


/* ============================================================
   SECTION F: CHART.JS VISUALIZATION
   ============================================================ */


/* ------------------------------------------------------------
   DESTROY OLD CHARTS
------------------------------------------------------------ */

function destroyCharts() {

    if (queueChart) {
        queueChart.destroy();
        queueChart = null;
    }

    if (utilizationChart) {
        utilizationChart.destroy();
        utilizationChart = null;
    }
}


/* ------------------------------------------------------------
   CREATE CHARTS
------------------------------------------------------------ */

function initializeCharts() {

    if (typeof Chart === "undefined") {
        console.warn(
            "Chart.js is unavailable. Charts cannot be displayed."
        );
        return;
    }

    destroyCharts();

    const queueContext = $("queueChart").getContext("2d");

    queueChart = new Chart(queueContext, {

        type: "line",

        data: {
            labels: [0],
            datasets: [{
                label: "Waiting Customers",
                data: [0],
                borderColor: "#8a5939",
                backgroundColor: "rgba(138, 89, 57, 0.12)",
                borderWidth: 2,
                stepped: "after",
                fill: true,
                pointRadius: 2,
                tension: 0
            }]
        },

        options: {
            responsive: true,
            maintainAspectRatio: false,

            animation: false,

            plugins: {
                legend: {
                    display: false
                }
            },

            scales: {
                x: {
                    title: {
                        display: true,
                        text: "Simulation Time (minutes)"
                    }
                },

                y: {
                    beginAtZero: true,
                    ticks: {
                        precision: 0
                    },
                    title: {
                        display: true,
                        text: "Queue Length"
                    }
                }
            }
        }
    });


    const utilizationContext = $("utilChart").getContext("2d");

    utilizationChart = new Chart(utilizationContext, {

        type: "bar",

        data: {
            labels: [],
            datasets: [{
                label: "Utilization (%)",
                data: [],
                backgroundColor: "#b88961",
                borderRadius: 5
            }]
        },

        options: {
            responsive: true,
            maintainAspectRatio: false,

            animation: false,

            plugins: {
                legend: {
                    display: false
                }
            },

            scales: {
                x: {
                    title: {
                        display: true,
                        text: "Barista"
                    }
                },

                y: {
                    beginAtZero: true,
                    max: 100,

                    title: {
                        display: true,
                        text: "Utilization (%)"
                    }
                }
            }
        }
    });
}


/* ------------------------------------------------------------
   UPDATE CHARTS
------------------------------------------------------------ */

function renderCharts() {

    if (!queueChart || !utilizationChart) {
        return;
    }

    const s = simulation;

    // Queue length over time.
    queueChart.data.labels = s.queueHistory.map(
        point => Number(point.time.toFixed(4))
    );

    queueChart.data.datasets[0].data =
        s.queueHistory.map(point => point.length);

    queueChart.update("none");

    // Utilization of each individual barista.
    const stats = s.getStatistics();

    utilizationChart.data.labels = s.servers.map(
        server => `Barista ${server.id}`
    );

    utilizationChart.data.datasets[0].data =
        stats.serverUtilization.map(
            utilization => utilization * 100
        );

    utilizationChart.update("none");
}


/* ============================================================
   SECTION G: EXECUTION MODES
   ============================================================ */


/* ------------------------------------------------------------
   STEP-BY-STEP EXECUTION
------------------------------------------------------------ */

function executeOneEvent() {

    if (!ensureSimulation()) {
        return false;
    }

    if (simulation.ended) {
        return false;
    }

    try {

        const event = simulation.step();

        if (!event) {
            return false;
        }

        lastHighlightedSequence = event.sequence;

        renderAll();

        return true;

    } catch (error) {

        clearAnimation();

        showError(
            "Simulation error: " + error.message
        );

        console.error(error);

        return false;
    }
}


/* ------------------------------------------------------------
   FULL SIMULATION MODE
------------------------------------------------------------ */

function executeFullSimulation() {

    if (!ensureSimulation()) {
        return;
    }

    clearAnimation();

    try {

        simulation.runToCompletion();

        if (simulation.lastEvent) {
            lastHighlightedSequence =
                simulation.lastEvent.sequence;
        }

        renderAll();

    } catch (error) {

        showError(
            "Simulation error: " + error.message
        );

        console.error(error);
    }
}


/* ------------------------------------------------------------
   ANIMATED RUN MODE
------------------------------------------------------------ */

/*
    In Step-by-Step mode, Run processes events one at a time
    using the selected animation speed.

    Full Simulation mode processes all events immediately.
*/

function startAnimatedRun() {

    if (!ensureSimulation()) {
        return;
    }

    if (simulation.ended) {
        return;
    }

    if (isAnimating) {

        clearAnimation();

        renderStatus();

        return;
    }

    isAnimating = true;

    const speed = Number(elements.speed.value);

    const interval = 1000 / speed;

    elements.runBtn.textContent = "⏸ Pause";

    renderStatus();

    animationTimer = setInterval(() => {

        if (!simulation || simulation.ended) {

            clearAnimation();
            renderAll();

            return;
        }

        const successful = executeOneEvent();

        if (!successful || simulation.ended) {

            clearAnimation();
            renderAll();
        }

    }, interval);
}


/* ------------------------------------------------------------
   RUN BUTTON ROUTING
------------------------------------------------------------ */

function handleRun() {

    if (isAnimating) {
        clearAnimation();
        renderStatus();
        return;
    }

    if (elements.mode.value === "full") {

        executeFullSimulation();

    } else {

        startAnimatedRun();
    }
}


/* ============================================================
   SECTION H: CSV EXPORT
   ============================================================ */


/*
    CSV values are escaped to preserve commas, quotes,
    and line breaks inside FEL snapshots.
*/

function escapeCSV(value) {

    const text = String(value ?? "");

    return '"' + text.replace(/"/g, '""') + '"';
}


function downloadCSV() {

    if (!simulation || simulation.trace.length === 0) {
        return;
    }

    const headers = [
        "Clock Time",
        "Event Type",
        "Customer ID",
        "Queue Length",
        "Server Status",
        "FEL Snapshot"
    ];

    const rows = simulation.trace.map(entry => [

        entry.time.toFixed(6),

        entry.type,

        entry.customerID === null
            ? ""
            : entry.customerID,

        entry.queueLength,

        entry.serverStatus,

        entry.felSnapshot

    ]);

    const csv = [
        headers.map(escapeCSV).join(","),
        ...rows.map(row => row.map(escapeCSV).join(","))
    ].join("\r\n");

    const blob = new Blob(
        ["\uFEFF" + csv],
        { type: "text/csv;charset=utf-8;" }
    );

    const url = URL.createObjectURL(blob);

    const link = document.createElement("a");

    link.href = url;
    link.download = "coffee_shop_event_trace.csv";

    document.body.appendChild(link);

    link.click();

    link.remove();

    URL.revokeObjectURL(url);
}


/* ============================================================
   SECTION I: EVENT LISTENERS
   ============================================================ */


/* ------------------------------------------------------------
   INPUT AND CONFIGURATION LISTENERS
------------------------------------------------------------ */

// Update traffic intensity immediately when rates change.
[
    elements.arrivalRate,
    elements.serviceRate,
    elements.servers
].forEach(input => {

    input.addEventListener("input", updateTrafficIntensity);
});


/*
    Changing simulation parameters resets the old simulation.
    This prevents mixing events from different configurations.
*/

[
    elements.arrivalRate,
    elements.serviceRate,
    elements.servers,
    elements.distribution,
    elements.limitValue,
    elements.seed
].forEach(input => {

    input.addEventListener("change", resetSimulation);
});


/* ------------------------------------------------------------
   SIMULATION LIMIT DROPDOWN
------------------------------------------------------------ */

elements.limitType.addEventListener("change", () => {

    if (elements.limitType.value === "time") {

        elements.limitLabel.textContent =
            "End Time (minutes)";

        elements.limitHelp.textContent =
            "Total simulation duration";

        elements.limitValue.step = "any";
        elements.limitValue.value = "120";

    } else {

        elements.limitLabel.textContent =
            "Maximum Arrivals";

        elements.limitHelp.textContent =
            "Number of permitted customer arrivals";

        elements.limitValue.step = "1";
        elements.limitValue.value = "100";
    }

    resetSimulation();
});


/* ------------------------------------------------------------
   EXECUTION MODE
------------------------------------------------------------ */

elements.mode.addEventListener("change", () => {

    /*
        Switching modes starts a clean simulation.
        This avoids accidentally carrying a partially processed
        event history into another execution mode.
    */

    resetSimulation();
});


/* ------------------------------------------------------------
   SPEED SLIDER
------------------------------------------------------------ */

elements.speed.addEventListener("input", () => {

    elements.speedValue.textContent =
        `${elements.speed.value} events/sec`;

    /*
        Restart the timer with the new interval if animation
        is already running.
    */

    if (isAnimating) {

        clearAnimation();

        if (simulation && !simulation.ended) {
            startAnimatedRun();
        }
    }
});


/* ------------------------------------------------------------
   BUTTON LISTENERS
------------------------------------------------------------ */

elements.runBtn.addEventListener("click", handleRun);


elements.stepBtn.addEventListener("click", () => {

    if (isAnimating) {
        return;
    }

    executeOneEvent();
});


elements.resetBtn.addEventListener("click", resetSimulation);


elements.downloadBtn.addEventListener("click", downloadCSV);


/* ============================================================
   SECTION J: APPLICATION STARTUP
   ============================================================ */

function initializeApplication() {

    updateTrafficIntensity();

    elements.speedValue.textContent =
        `${elements.speed.value} events/sec`;

    resetSimulation();

    /*
        Create an initial empty chart display.
        The actual simulation observations are added
        after the first event is processed.
    */

    if (typeof Chart !== "undefined") {
        initializeCharts();
    }
}


// Start the application.
initializeApplication();

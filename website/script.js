// ========================================
// 1. CURRENCY FORMATTING
// ========================================

function formatCurrency(amount) {
    return amount.toLocaleString("en-US", {
        style: "currency",
        currency: "USD",
        minimumFractionDigits: 2,
        maximumFractionDigits: 2
    });
}


// ========================================
// 2. EXPENSE TOTAL CALCULATOR
// ========================================

const expenseInput = document.getElementById("expenses");
const calculateButton = document.getElementById("calculate-button");
const totalDisplay = document.getElementById("total");

calculateButton.addEventListener("click", () => {
    const input = expenseInput.value.trim();

    if (input === "") {
        totalDisplay.textContent = "Enter expenses";
        return;
    }

    const expenses = input.split(",").map(value => {
        return Number(value.trim());
    });

    const validExpenses = expenses.every(expense => {
        return Number.isFinite(expense) && expense >= 0;
    });

    if (!validExpenses) {
        totalDisplay.textContent = "Invalid input";
        return;
    }

    const total = expenses.reduce((sum, expense) => {
        return sum + expense;
    }, 0);

    totalDisplay.textContent = formatCurrency(total);
});


// ========================================
// 3. RECURRING EXPENSE CALCULATOR
// ========================================

const recurringAmountInput =
    document.getElementById("recurring-amount");

const frequencyInput =
    document.getElementById("frequency");

const recurringButton =
    document.getElementById("recurring-button");

const monthlyCostDisplay =
    document.getElementById("monthly-cost");

const annualCostDisplay =
    document.getElementById("annual-cost");

recurringButton.addEventListener("click", () => {
    const amount = Number(recurringAmountInput.value);
    const frequency = frequencyInput.value;

    if (
        recurringAmountInput.value.trim() === "" ||
        !Number.isFinite(amount) ||
        amount < 0
    ) {
        monthlyCostDisplay.textContent = "Invalid input";
        annualCostDisplay.textContent = "Invalid input";
        return;
    }

    let annualCost;

    switch (frequency) {
        case "weekly":
            annualCost = amount * 52;
            break;

        case "biweekly":
            annualCost = amount * 26;
            break;

        case "monthly":
            annualCost = amount * 12;
            break;

        case "yearly":
            annualCost = amount;
            break;

        default:
            monthlyCostDisplay.textContent = "Invalid frequency";
            annualCostDisplay.textContent = "Invalid frequency";
            return;
    }

    monthlyCostDisplay.textContent = formatCurrency(annualCost / 12);
    annualCostDisplay.textContent = formatCurrency(annualCost);
});


// ========================================
// 4. CALENDAR HELPER FUNCTIONS
// ========================================

function isLeapYear(year) {
    return year % 400 === 0 ||
        (year % 4 === 0 && year % 100 !== 0);
}


function daysInMonth(year, month) {
    const monthLengths = [
        31,
        isLeapYear(year) ? 29 : 28,
        31,
        30,
        31,
        30,
        31,
        31,
        30,
        31,
        30,
        31
    ];

    return monthLengths[month - 1];
}


function formatDate(year, month, day) {
    const paddedMonth = String(month).padStart(2, "0");
    const paddedDay = String(day).padStart(2, "0");

    return `${year}-${paddedMonth}-${paddedDay}`;
}


// ========================================
// 5. MONTHLY PAYMENT DATE CALCULATOR
// ========================================

const startDateInput = document.getElementById("start-date");
const paymentCountInput =
    document.getElementById("number-of-payments");

const calendarButton = document.getElementById("calendar-button");
const calendarResults = document.getElementById("calendar-results");

calendarButton.addEventListener("click", () => {
    const startDate = startDateInput.value;
    const paymentCount = Number(paymentCountInput.value);

    if (!startDate) {
        calendarResults.textContent = "Please select a starting date.";
        return;
    }

    if (
        !Number.isInteger(paymentCount) ||
        paymentCount < 1 ||
        paymentCount > 24
    ) {
        calendarResults.textContent =
            "Enter a number of payments between 1 and 24.";
        return;
    }

    const [startYear, startMonth, startDay] =
        startDate.split("-").map(Number);

    if (
        !startYear ||
        startMonth < 1 ||
        startMonth > 12 ||
        startDay < 1 ||
        startDay > daysInMonth(startYear, startMonth)
    ) {
        calendarResults.textContent = "Invalid starting date.";
        return;
    }

    // Preserve the original payment day.
    const anchorDay = startDay;

    let year = startYear;
    let month = startMonth;

    calendarResults.innerHTML = "";

    const heading = document.createElement("p");
    heading.textContent = "Your monthly payment schedule:";
    calendarResults.appendChild(heading);

    for (let i = 0; i < paymentCount; i++) {
        const adjustedDay = Math.min(
            anchorDay,
            daysInMonth(year, month)
        );

        const paymentDate = formatDate(
            year,
            month,
            adjustedDay
        );

        const paymentRow = document.createElement("div");
        paymentRow.className = "schedule-row";

        paymentRow.textContent =
            `Payment ${i + 1}: ${paymentDate}`;

        calendarResults.appendChild(paymentRow);

        // Advance one month.
        month++;

        if (month > 12) {
            month = 1;
            year++;
        }
    }
});


// ========================================
// 6. LEAP YEAR CHECKER
// ========================================

const leapYearInput = document.getElementById("leap-year");
const leapButton = document.getElementById("leap-button");
const leapResult = document.getElementById("leap-result");

leapButton.addEventListener("click", () => {
    const year = Number(leapYearInput.value);

    if (
        leapYearInput.value.trim() === "" ||
        !Number.isInteger(year) ||
        year < 1
    ) {
        leapResult.textContent = "Invalid year";
        return;
    }

    if (isLeapYear(year)) {
        leapResult.textContent = "Leap year";
    } else {
        leapResult.textContent = "Not a leap year";
    }
});

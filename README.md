# Lean Budget Engine

A formally verified financial calculation engine built with **Lean 4**, extending the recurring expense and budgeting functionality of my Flash Financial Savings application.

**[View Live Website](https://eesha-sivakumar.github.io/lean-budget-engine/)** | **[View Source Code](https://github.com/eesha-sivakumar/lean-budget-engine)**

## Overview

Lean Budget Engine explores how formal verification can improve the reliability of financial software. It implements budgeting calculations, recurring payment schedules, calendar date handling, and input validation, alongside mathematical theorems that establish important properties of the implementation.

The project builds on the recurring expense functionality developed for Flash Financial Savings, translating key scheduling and calculation concepts into Lean 4.

## Features

- **Financial calculations:** Expense totals, budget calculations, and recurring expense costs.
- **Recurring payments:** Weekly, biweekly, monthly, and yearly recurrence schedules.
- **Calendar handling:** Date advancement, leap-year calculations, and month-end adjustments.
- **Anchor-day preservation:** Maintains the original scheduled day when advancing payments across months of different lengths.
- **Input validation:** Rejects invalid calendar dates, zero recurrence intervals, and zero anchor days.
- **Payment records:** Creates and advances recurring payment records while preserving expense IDs and payment amounts.

## Live Demo

The project website includes interactive demonstrations of:

- Expense total calculations.
- Recurring expense cost calculations.
- Monthly payment date generation with anchor-day preservation.
- Leap-year checking.

The interactive website demonstrations are implemented in JavaScript and illustrate the financial logic modeled in the Lean project.

## Formal Verification

The engine includes Lean 4 theorems that establish properties of its implementation, including:

- Adding an expense does not decrease the total expense amount.
- Advancing a payment by zero months preserves the original payment.
- Invalid dates and recurrence inputs are rejected by safe advancement.
- Valid dates have months and days within their permitted ranges.
- Recurrence advancement follows the specified weekly and biweekly day intervals.
- Creating a payment preserves its associated expense ID and amount.
- Monthly payment advancement preserves the payment's expense association and amount.
- Processing the same payment twice does not create duplicate records.
- Processing invalid payments preserves existing payment records.

These proofs use Lean's type system and theorem-proving capabilities to verify properties rather than relying exclusively on example-based testing.

## Technologies

- Lean 4
- Functional programming
- Theorem proving
- Formal verification
- Mathematical reasoning
- HTML, CSS, and JavaScript (interactive project website)

## Getting Started

### Prerequisites

Install Lean 4 and Lake.

### Run the project

Clone the repository:

git clone https://github.com/eesha-sivakumar/lean-budget-engine.git
cd lean-budget-engine

Build the project:

lake build

Run the executable:

lake exe budgetengine

To compile and evaluate the main implementation directly:

lake env lean BudgetEngine/Basic.lean

The implementation includes example evaluations using `#eval` to demonstrate financial calculations, recurring payment schedules, and calendar behavior.

## Connection to Flash Financial Savings

This project extends concepts from Flash Financial Savings, a full-stack budgeting application built with Node.js, Express.js, PostgreSQL, and JavaScript.

While Flash Financial Savings focuses on implementing practical budgeting functionality, Lean Budget Engine explores how formal verification can establish correctness guarantees for selected financial calculations and recurring payment operations.

Together, the projects demonstrate an interest in both practical software engineering and the mathematical foundations of reliable software.

## Future Improvements

- Expand formal proofs for calendar advancement and recurrence validity.
- Add additional verification properties for financial calculations and payment processing.
- Explore integration between the Lean engine and the existing budgeting application.

## Author

**Eesha Sivakumar**  
B.S. Computer Science, University of Colorado Boulder  
[GitHub](https://github.com/eesha-sivakumar) · [LinkedIn](https://linkedin.com/in/eesha-sivakumar-198348300/)

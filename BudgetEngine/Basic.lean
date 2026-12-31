
-- ==========================================
-- 1. EXPENSE TOTALS
-- ==========================================

def totalExpenses (expenses : List Nat) : Nat :=
  expenses.sum

#eval totalExpenses [2500, 1500, 3000]

theorem adding_expense_never_decreases_total
    (expenses : List Nat) (newExpense : Nat) :
    totalExpenses (expenses ++ [newExpense]) ≥ totalExpenses expenses := by
  simp [totalExpenses, List.sum_append]


-- ==========================================
-- 2. REMAINING BUDGET
-- ==========================================

def remainingBudget (budget expenses : Nat) : Nat :=
  budget - expenses

#eval remainingBudget 10000 3500
#eval remainingBudget 10000 12000

theorem remaining_never_exceeds_budget
    (budget expenses : Nat) :
    remainingBudget budget expenses ≤ budget := by
  simp [remainingBudget]

theorem overspending_leaves_zero
    (budget expenses : Nat)
    (h : budget ≤ expenses) :
    remainingBudget budget expenses = 0 := by
  simp [remainingBudget]
  omega

theorem remaining_budget_when_not_overspent
    (budget expenses : Nat)
    (h : expenses ≤ budget) :
    remainingBudget budget expenses + expenses = budget := by
  exact Nat.sub_add_cancel h


-- ==========================================
-- 3. OVERSPENDING
-- ==========================================

def overspendingAmount (budget expenses : Nat) : Nat :=
  expenses - budget

#eval overspendingAmount 10000 12000
#eval overspendingAmount 10000 8000

theorem no_overspending_within_budget
    (budget expenses : Nat)
    (h : expenses ≤ budget) :
    overspendingAmount budget expenses = 0 := by
  simp [overspendingAmount]
  omega

theorem overspending_is_exact_difference
    (budget expenses : Nat) :
    overspendingAmount budget expenses = expenses - budget := by
  rfl


-- ==========================================
-- 4. BASIC RECURRING EXPENSE TOTALS
-- ==========================================

def recurringExpenseTotal (amount occurrences : Nat) : Nat :=
  amount * occurrences

#eval recurringExpenseTotal 1500 3
#eval recurringExpenseTotal 5000 6

theorem more_occurrences_never_decrease_cost
    (amount occurrences additionalOccurrences : Nat) :
    recurringExpenseTotal amount (occurrences + additionalOccurrences) ≥
    recurringExpenseTotal amount occurrences := by
  simp [recurringExpenseTotal]
  exact Nat.mul_le_mul_left amount
    (Nat.le_add_right occurrences additionalOccurrences)


-- ==========================================
-- 5. RECURRENCE FREQUENCIES
-- ==========================================

inductive RecurrenceFrequency where
  | weekly
  | biweekly
  | monthly
  | yearly
  deriving Repr, DecidableEq

def occurrencesPerYear (frequency : RecurrenceFrequency) : Nat :=
  match frequency with
  | .weekly => 52
  | .biweekly => 26
  | .monthly => 12
  | .yearly => 1

#eval RecurrenceFrequency.weekly
#eval RecurrenceFrequency.monthly
#eval RecurrenceFrequency.yearly

#eval occurrencesPerYear .weekly
#eval occurrencesPerYear .monthly
#eval occurrencesPerYear .yearly


-- ==========================================
-- 6. ANNUAL RECURRING EXPENSE CALCULATIONS
-- ==========================================

def annualRecurringExpense (amount : Nat)
    (frequency : RecurrenceFrequency) : Nat :=
  recurringExpenseTotal amount (occurrencesPerYear frequency)

#eval annualRecurringExpense 1500 .weekly
#eval annualRecurringExpense 1500 .monthly
#eval annualRecurringExpense 1500 .yearly

theorem weekly_cost_at_least_monthly_cost
    (amount : Nat) :
    annualRecurringExpense amount .weekly ≥
    annualRecurringExpense amount .monthly := by
  simp [annualRecurringExpense, recurringExpenseTotal, occurrencesPerYear]
  exact Nat.mul_le_mul_left amount (by omega)

theorem monthly_cost_at_least_yearly_cost
    (amount : Nat) :
    annualRecurringExpense amount .monthly ≥
    annualRecurringExpense amount .yearly := by
  simp [annualRecurringExpense, recurringExpenseTotal, occurrencesPerYear]
  calc
    amount = amount * 1 := by simp
    _ ≤ amount * 12 := Nat.mul_le_mul_left amount (by omega)


-- ==========================================
-- 7. RECURRENCE INTERVALS
-- ==========================================

def occurrencesPerYearWithInterval
    (frequency : RecurrenceFrequency)
    (interval : Nat) : Nat :=
  match frequency with
  | .weekly => 52 / interval
  | .biweekly => 26 / interval
  | .monthly => 12 / interval
  | .yearly => 1 / interval

def annualRecurringExpenseWithInterval
    (amount : Nat)
    (frequency : RecurrenceFrequency)
    (interval : Nat) : Nat :=
  recurringExpenseTotal amount
    (occurrencesPerYearWithInterval frequency interval)

#eval occurrencesPerYearWithInterval .weekly 2
#eval occurrencesPerYearWithInterval .monthly 3
#eval occurrencesPerYearWithInterval .yearly 1

#eval annualRecurringExpenseWithInterval 1500 .weekly 2
#eval annualRecurringExpenseWithInterval 1500 .monthly 3
#eval annualRecurringExpenseWithInterval 1500 .yearly 1


-- ==========================================
-- 8. MONTHLY RECURRING EXPENSE CALCULATIONS
-- ==========================================

def monthlyRecurringExpense (amount : Nat)
    (frequency : RecurrenceFrequency) : Nat :=
  match frequency with
  | .weekly => amount * 52 / 12
  | .biweekly => amount * 26 / 12
  | .monthly => amount
  | .yearly => amount / 12

#eval monthlyRecurringExpense 1500 .weekly
#eval monthlyRecurringExpense 1500 .biweekly
#eval monthlyRecurringExpense 1500 .monthly
#eval monthlyRecurringExpense 1500 .yearly

theorem weekly_monthly_cost_at_least_biweekly
    (amount : Nat) :
    monthlyRecurringExpense amount .weekly ≥
    monthlyRecurringExpense amount .biweekly := by
  simp [monthlyRecurringExpense]
  omega

theorem biweekly_monthly_cost_at_least_monthly
    (amount : Nat) :
    monthlyRecurringExpense amount .biweekly ≥
    monthlyRecurringExpense amount .monthly := by
  simp [monthlyRecurringExpense]
  omega

theorem monthly_cost_at_least_yearly
    (amount : Nat) :
    monthlyRecurringExpense amount .monthly ≥
    monthlyRecurringExpense amount .yearly := by
  simp [monthlyRecurringExpense]
  omega


-- ==========================================
-- 9. RECURRENCE INTERVAL VALIDATION
-- ==========================================

def validRecurrenceInterval (interval : Nat) : Bool :=
  interval > 0

def safeOccurrencesPerYear
    (frequency : RecurrenceFrequency)
    (interval : Nat) : Option Nat :=
  if validRecurrenceInterval interval then
    some (occurrencesPerYearWithInterval frequency interval)
  else
    none

#eval safeOccurrencesPerYear .weekly 2
#eval safeOccurrencesPerYear .monthly 3
#eval safeOccurrencesPerYear .monthly 0

theorem valid_interval_produces_result
    (frequency : RecurrenceFrequency)
    (interval : Nat)
    (h : interval > 0) :
    safeOccurrencesPerYear frequency interval =
      some (occurrencesPerYearWithInterval frequency interval) := by
  simp [safeOccurrencesPerYear, validRecurrenceInterval, h]

theorem zero_interval_returns_none
    (frequency : RecurrenceFrequency) :
    safeOccurrencesPerYear frequency 0 = none := by
  simp [safeOccurrencesPerYear, validRecurrenceInterval]


-- ==========================================
-- 10. INTERVAL-AWARE MONTHLY CALCULATIONS
-- ==========================================

def monthlyRecurringExpenseWithInterval
    (amount : Nat)
    (frequency : RecurrenceFrequency)
    (interval : Nat) : Nat :=
  match frequency with
  | .weekly => amount * 52 / (12 * interval)
  | .biweekly => amount * 26 / (12 * interval)
  | .monthly => amount * 1 / interval
  | .yearly => amount / (12 * interval)

#eval monthlyRecurringExpenseWithInterval 1500 .weekly 1
#eval monthlyRecurringExpenseWithInterval 1500 .biweekly 1
#eval monthlyRecurringExpenseWithInterval 1500 .monthly 2
#eval monthlyRecurringExpenseWithInterval 1500 .yearly 1


-- ==========================================
-- 11. SAFE MONTHLY CALCULATIONS
-- ==========================================

def safeMonthlyRecurringExpense
    (amount : Nat)
    (frequency : RecurrenceFrequency)
    (interval : Nat) : Option Nat :=
  if validRecurrenceInterval interval then
    some (monthlyRecurringExpenseWithInterval amount frequency interval)
  else
    none

#eval safeMonthlyRecurringExpense 1500 .monthly 2
#eval safeMonthlyRecurringExpense 1500 .monthly 0

theorem valid_monthly_interval_produces_result
    (amount : Nat)
    (frequency : RecurrenceFrequency)
    (interval : Nat)
    (h : interval > 0) :
    safeMonthlyRecurringExpense amount frequency interval =
      some (monthlyRecurringExpenseWithInterval amount frequency interval) := by
  simp [safeMonthlyRecurringExpense, validRecurrenceInterval, h]

theorem zero_monthly_interval_returns_none
    (amount : Nat)
    (frequency : RecurrenceFrequency) :
    safeMonthlyRecurringExpense amount frequency 0 = none := by
  simp [safeMonthlyRecurringExpense, validRecurrenceInterval]


-- ==========================================
-- 12. RECURRING EXPENSE STRUCTURE
-- ==========================================

structure RecurringExpense where
  name : String
  amount : Nat
  frequency : RecurrenceFrequency
  interval : Nat
  deriving Repr

def netflixSubscription : RecurringExpense :=
  {
    name := "Netflix"
    amount := 1500
    frequency := .monthly
    interval := 1
  }

#eval netflixSubscription

def calculateAnnualCost (expense : RecurringExpense) : Option Nat :=
  match safeOccurrencesPerYear expense.frequency expense.interval with
  | some occurrences =>
      some (recurringExpenseTotal expense.amount occurrences)
  | none => none

#eval calculateAnnualCost netflixSubscription

theorem annual_cost_of_valid_expense
    (expense : RecurringExpense)
    (h : expense.interval > 0) :
    calculateAnnualCost expense =
      some (recurringExpenseTotal expense.amount
        (occurrencesPerYearWithInterval expense.frequency expense.interval)) := by
  simp [calculateAnnualCost, safeOccurrencesPerYear,
    validRecurrenceInterval, h]


-- ==========================================
-- 13. MONTHLY COST FOR AN EXPENSE RECORD
-- ==========================================

def calculateMonthlyCost (expense : RecurringExpense) : Option Nat :=
  safeMonthlyRecurringExpense
    expense.amount
    expense.frequency
    expense.interval

#eval calculateMonthlyCost netflixSubscription


-- ==========================================
-- 14. PROPERTIES OF RECURRENCE INTERVALS
-- ==========================================

theorem larger_interval_does_not_increase_monthly_cost
    (amount interval1 interval2 : Nat)
    (h : interval1 ≤ interval2)
    (h1 : interval1 > 0) :
    monthlyRecurringExpenseWithInterval amount .monthly interval2 ≤
    monthlyRecurringExpenseWithInterval amount .monthly interval1 := by
  simp [monthlyRecurringExpenseWithInterval]
  exact Nat.div_le_div_left h h1

theorem larger_interval_does_not_increase_monthly_cost_any_frequency
    (amount interval1 interval2 : Nat)
    (frequency : RecurrenceFrequency)
    (h : interval1 ≤ interval2)
    (h1 : interval1 > 0) :
    monthlyRecurringExpenseWithInterval amount frequency interval2 ≤
    monthlyRecurringExpenseWithInterval amount frequency interval1 := by
  cases frequency with
  | weekly =>
      simp [monthlyRecurringExpenseWithInterval]
      exact Nat.div_le_div_left (Nat.mul_le_mul_left 12 h) (by omega)
  | biweekly =>
      simp [monthlyRecurringExpenseWithInterval]
      exact Nat.div_le_div_left (Nat.mul_le_mul_left 12 h) (by omega)
  | monthly =>
      simp [monthlyRecurringExpenseWithInterval]
      exact Nat.div_le_div_left h h1
  | yearly =>
      simp [monthlyRecurringExpenseWithInterval]
      exact Nat.div_le_div_left (Nat.mul_le_mul_left 12 h) (by omega)


-- ==========================================
-- 15. AGGREGATING RECURRING EXPENSES
-- ==========================================

def totalMonthlyRecurringCost : List RecurringExpense → Option Nat
  | [] => some 0
  | expense :: expenses =>
      match calculateMonthlyCost expense, totalMonthlyRecurringCost expenses with
      | some cost, some total => some (cost + total)
      | _, _ => none

theorem adding_monthly_recurring_expense_adds_to_total
    (expense : RecurringExpense)
    (expenses : List RecurringExpense)
    (cost total : Nat)
    (hExpense : calculateMonthlyCost expense = some cost)
    (hExpenses : totalMonthlyRecurringCost expenses = some total) :
    totalMonthlyRecurringCost (expense :: expenses) =
      some (cost + total) := by
  simp [totalMonthlyRecurringCost, hExpense, hExpenses]

def totalAnnualRecurringCost : List RecurringExpense → Option Nat
  | [] => some 0
  | expense :: expenses =>
      match calculateAnnualCost expense, totalAnnualRecurringCost expenses with
      | some cost, some total => some (cost + total)
      | _, _ => none

def spotifySubscription : RecurringExpense :=
  {
    name := "Spotify"
    amount := 1200
    frequency := .monthly
    interval := 1
  }

def gymMembership : RecurringExpense :=
  {
    name := "Gym"
    amount := 3000
    frequency := .monthly
    interval := 2
  }

def myRecurringExpenses : List RecurringExpense :=
  [netflixSubscription, spotifySubscription, gymMembership]

#eval totalMonthlyRecurringCost myRecurringExpenses
#eval totalAnnualRecurringCost myRecurringExpenses

theorem adding_recurring_expense_adds_to_total
    (expense : RecurringExpense)
    (expenses : List RecurringExpense)
    (cost total : Nat)
    (hExpense : calculateAnnualCost expense = some cost)
    (hExpenses : totalAnnualRecurringCost expenses = some total) :
    totalAnnualRecurringCost (expense :: expenses) =
      some (cost + total) := by
  simp [totalAnnualRecurringCost, hExpense, hExpenses]


-- ==========================================
-- 16. CALENDAR DATE REPRESENTATION
-- ==========================================

structure CalendarDate where
  year : Nat
  month : Nat
  day : Nat
  deriving Repr, DecidableEq

def january31 : CalendarDate :=
  {
    year := 2027
    month := 1
    day := 31
  }

#eval january31

def isLeapYear (year : Nat) : Bool :=
  year % 400 == 0 || (year % 4 == 0 && year % 100 != 0)

def daysInMonth (year month : Nat) : Nat :=
  match month with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeapYear year then 29 else 28
  | _ => 0

#eval daysInMonth 2027 1
#eval daysInMonth 2027 2
#eval daysInMonth 2028 2
#eval daysInMonth 2027 4

def validCalendarDate (date : CalendarDate) : Bool :=
  date.month ≥ 1 &&
  date.month ≤ 12 &&
  date.day ≥ 1 &&
  date.day ≤ daysInMonth date.year date.month

#eval validCalendarDate january31

#eval validCalendarDate {
  year := 2027
  month := 2
  day := 30
}

#eval validCalendarDate {
  year := 2028
  month := 2
  day := 29
}

#eval validCalendarDate {
  year := 2027
  month := 13
  day := 1
}

def nextMonth (date : CalendarDate) : CalendarDate :=
  if date.month == 12 then
    {
      year := date.year + 1
      month := 1
      day := date.day
    }
  else
    {
      year := date.year
      month := date.month + 1
      day := date.day
    }

def nextMonthAdjusted (date : CalendarDate) : CalendarDate :=
  let next := nextMonth date
  {
    year := next.year
    month := next.month
    day := min date.day (daysInMonth next.year next.month)
  }

def nextMonthWithAnchor
    (date : CalendarDate)
    (anchorDay : Nat) : CalendarDate :=
  let next := nextMonth date
  {
    year := next.year
    month := next.month
    day := min anchorDay (daysInMonth next.year next.month)
  }

#eval nextMonthAdjusted january31

#eval nextMonthWithAnchor january31 31

#eval nextMonthWithAnchor
  (nextMonthWithAnchor january31 31) 31

#eval nextMonthWithAnchor
  (nextMonthWithAnchor
    (nextMonthWithAnchor january31 31) 31) 31

theorem days_in_valid_month_is_positive
    (year month : Nat)
    (hMonthLow : 1 ≤ month)
    (hMonthHigh : month ≤ 12) :
    0 < daysInMonth year month := by
  by_cases h1 : month = 1
  · simp [daysInMonth, h1]
  · by_cases h2 : month = 2
    · simp [daysInMonth, h2]
      split <;> omega
    · by_cases h3 : month = 3
      · simp [daysInMonth, h3]
      · by_cases h4 : month = 4
        · simp [daysInMonth, h4]
        · by_cases h5 : month = 5
          · simp [daysInMonth, h5]
          · by_cases h6 : month = 6
            · simp [daysInMonth, h6]
            · by_cases h7 : month = 7
              · simp [daysInMonth, h7]
              · by_cases h8 : month = 8
                · simp [daysInMonth, h8]
                · by_cases h9 : month = 9
                  · simp [daysInMonth, h9]
                  · by_cases h10 : month = 10
                    · simp [daysInMonth, h10]
                    · by_cases h11 : month = 11
                      · simp [daysInMonth, h11]
                      · have h12 : month = 12 := by omega
                        simp [daysInMonth, h12]

theorem next_month_adjusted_is_valid
    (date : CalendarDate)
    (h : validCalendarDate date = true) :
    validCalendarDate (nextMonthAdjusted date) = true := by

  simp only [validCalendarDate, Bool.and_eq_true,
    decide_eq_true_eq] at h

  rcases h with ⟨⟨⟨hMonthLow, hMonthHigh⟩, hDayLow⟩, hDayHigh⟩

  let next := nextMonth date

  have hNextMonthLow : 1 ≤ next.month := by
    dsimp [next, nextMonth]
    by_cases hm : date.month = 12
    · simp [hm]
    · simp [hm]

  have hNextMonthHigh : next.month ≤ 12 := by
    dsimp [next, nextMonth]
    by_cases hm : date.month = 12
    · simp [hm]
    · simp [hm]
      omega

  have hNextDaysPositive :
      0 < daysInMonth next.year next.month :=
    days_in_valid_month_is_positive
      next.year next.month hNextMonthLow hNextMonthHigh

  have hAdjustedDayLow :
      1 ≤ min date.day (daysInMonth next.year next.month) :=
    Nat.le_min.mpr ⟨by omega, hNextDaysPositive⟩

  have hAdjustedDayHigh :
      min date.day (daysInMonth next.year next.month) ≤
        daysInMonth next.year next.month :=
    Nat.min_le_right _ _

  change
    (((next.month ≥ 1 && next.month ≤ 12) &&
      min date.day (daysInMonth next.year next.month) ≥ 1) &&
      min date.day (daysInMonth next.year next.month) ≤
        daysInMonth next.year next.month) = true

  simp only [Bool.and_eq_true, decide_eq_true_eq]

  exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩

theorem next_month_with_anchor_is_valid
    (date : CalendarDate)
    (anchorDay : Nat)
    (hValid : validCalendarDate date = true)
    (hAnchor : 1 ≤ anchorDay) :
    validCalendarDate (nextMonthWithAnchor date anchorDay) = true := by

  simp only [validCalendarDate, Bool.and_eq_true,
    decide_eq_true_eq] at hValid

  rcases hValid with
    ⟨⟨⟨hMonthLow, hMonthHigh⟩, hDayLow⟩, hDayHigh⟩

  let next := nextMonth date

  have hNextMonthLow : 1 ≤ next.month := by
    dsimp [next, nextMonth]
    by_cases hm : date.month = 12
    · simp [hm]
    · simp [hm]

  have hNextMonthHigh : next.month ≤ 12 := by
    dsimp [next, nextMonth]
    by_cases hm : date.month = 12
    · simp [hm]
    · simp [hm]
      omega

  have hNextDaysPositive :
      0 < daysInMonth next.year next.month :=
    days_in_valid_month_is_positive
      next.year next.month hNextMonthLow hNextMonthHigh

  have hAdjustedDayLow :
      1 ≤ min anchorDay (daysInMonth next.year next.month) :=
    Nat.le_min.mpr ⟨hAnchor, hNextDaysPositive⟩

  have hAdjustedDayHigh :
      min anchorDay (daysInMonth next.year next.month) ≤
        daysInMonth next.year next.month :=
    Nat.min_le_right _ _

  change
    (((next.month ≥ 1 && next.month ≤ 12) &&
      min anchorDay (daysInMonth next.year next.month) ≥ 1) &&
      min anchorDay (daysInMonth next.year next.month) ≤
        daysInMonth next.year next.month) = true

  simp only [Bool.and_eq_true, decide_eq_true_eq]

  exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩


-- ==========================================
-- 17. RECURRING PAYMENT TRACKING
-- ==========================================

structure RecurringPayment where
  recurringExpenseId : Nat
  dueDate : CalendarDate
  anchorDay : Nat
  amount : Nat
  deriving Repr, DecidableEq

def netflixJanuaryPayment : RecurringPayment :=
  {
    recurringExpenseId := 1
    dueDate := {
      year := 2027
      month := 1
      day := 31
    }
    anchorDay := 31
    amount := 1500
  }

#eval netflixJanuaryPayment


-- ==========================================
-- 18. DUPLICATE PAYMENT DETECTION
-- ==========================================

def samePaymentSchedule
    (payment1 payment2 : RecurringPayment) : Bool :=
  decide (
    payment1.recurringExpenseId = payment2.recurringExpenseId ∧
    payment1.dueDate = payment2.dueDate
  )

def paymentAlreadyRecorded
    (payment : RecurringPayment)
    (payments : List RecurringPayment) : Bool :=
  payments.any (fun existing =>
    samePaymentSchedule payment existing
  )

def recordedPayments : List RecurringPayment :=
  [netflixJanuaryPayment]

#eval paymentAlreadyRecorded netflixJanuaryPayment recordedPayments

def netflixFebruaryPayment : RecurringPayment :=
  {
    recurringExpenseId := 1
    dueDate := {
      year := 2027
      month := 2
      day := 28
    }
    anchorDay := 31
    amount := 1500
  }

#eval paymentAlreadyRecorded netflixFebruaryPayment recordedPayments

theorem payment_in_list_is_detected
    (payment : RecurringPayment)
    (payments : List RecurringPayment)
    (h : payment ∈ payments) :
    paymentAlreadyRecorded payment payments = true := by
  induction payments with
  | nil =>
      simp at h
  | cons existing rest ih =>
      simp only [List.mem_cons] at h
      rcases h with hEqual | hRest
      · subst payment
        simp [paymentAlreadyRecorded, samePaymentSchedule]
      · have hRecorded := ih hRest
        unfold paymentAlreadyRecorded at hRecorded
        change
          samePaymentSchedule payment existing ||
          rest.any (fun item => samePaymentSchedule payment item) = true
        rw [Bool.or_eq_true]
        right
        exact hRecorded

theorem detected_payment_has_matching_entry
    (payment : RecurringPayment)
    (payments : List RecurringPayment)
    (h : paymentAlreadyRecorded payment payments = true) :
    ∃ existing ∈ payments,
      samePaymentSchedule payment existing = true := by
  unfold paymentAlreadyRecorded at h
  simp only [List.any_eq_true] at h
  exact h

theorem different_due_dates_are_not_duplicates
    (payment1 payment2 : RecurringPayment)
    (h : payment1.dueDate ≠ payment2.dueDate) :
    samePaymentSchedule payment1 payment2 = false := by
  unfold samePaymentSchedule
  simp
  intro _hId hDueDate
  exact h hDueDate

theorem different_expense_ids_are_not_duplicates
    (payment1 payment2 : RecurringPayment)
    (h : payment1.recurringExpenseId ≠ payment2.recurringExpenseId) :
    samePaymentSchedule payment1 payment2 = false := by
  unfold samePaymentSchedule
  simp
  intro hId _
  exact h hId


-- ==========================================
-- 19. PAYMENT VALIDATION
-- ==========================================

def validRecurringPayment (payment : RecurringPayment) : Bool :=
  payment.amount > 0

#eval validRecurringPayment netflixJanuaryPayment

#eval validRecurringPayment
  { recurringExpenseId := 2
    dueDate := { year := 2027, month := 1, day := 31 }
    anchorDay := 31
    amount := 0 }

theorem valid_payment_has_positive_amount
    (payment : RecurringPayment)
    (h : validRecurringPayment payment = true) :
    payment.amount > 0 := by
  unfold validRecurringPayment at h
  exact of_decide_eq_true h

theorem positive_amount_makes_payment_valid
    (payment : RecurringPayment)
    (h : payment.amount > 0) :
    validRecurringPayment payment = true := by
  unfold validRecurringPayment
  exact decide_eq_true h

theorem payment_amount_does_not_affect_duplicate_detection
    (payment1 payment2 : RecurringPayment)
    (hId : payment1.recurringExpenseId = payment2.recurringExpenseId)
    (hDate : payment1.dueDate = payment2.dueDate) :
    samePaymentSchedule payment1 payment2 = true := by
  unfold samePaymentSchedule
  simp [hId, hDate]


-- ==========================================
-- 20. RECORDING PAYMENTS
-- ==========================================

def recordPayment
    (payment : RecurringPayment)
    (payments : List RecurringPayment) : List RecurringPayment :=
  if paymentAlreadyRecorded payment payments then
    payments
  else
    payment :: payments

#eval recordPayment netflixJanuaryPayment recordedPayments
#eval recordPayment netflixFebruaryPayment recordedPayments

theorem recording_existing_payment_preserves_list
    (payment : RecurringPayment)
    (payments : List RecurringPayment)
    (h : paymentAlreadyRecorded payment payments = true) :
    recordPayment payment payments = payments := by
  unfold recordPayment
  simp [h]

theorem recording_new_payment_adds_it
    (payment : RecurringPayment)
    (payments : List RecurringPayment)
    (h : paymentAlreadyRecorded payment payments = false) :
    recordPayment payment payments = payment :: payments := by
  unfold recordPayment
  simp [h]

theorem recording_new_payment_preserves_previous_payments
    (payment : RecurringPayment)
    (payments : List RecurringPayment)
    (h : paymentAlreadyRecorded payment payments = false)
    (existing : RecurringPayment)
    (hExisting : existing ∈ payments) :
    existing ∈ recordPayment payment payments := by
  rw [recording_new_payment_adds_it payment payments h]
  simp
  exact Or.inr hExisting

theorem recording_new_payment_preserves_amount
    (payment : RecurringPayment)
    (payments : List RecurringPayment)
    (h : paymentAlreadyRecorded payment payments = false) :
    (recordPayment payment payments).head? = some payment := by
  rw [recording_new_payment_adds_it payment payments h]
  rfl


-- ==========================================
-- 21. PAYMENT PROCESSING
-- ==========================================

def processPayment
    (payment : RecurringPayment)
    (payments : List RecurringPayment) : List RecurringPayment :=
  if validRecurringPayment payment then
    recordPayment payment payments
  else
    payments

#eval processPayment netflixFebruaryPayment recordedPayments
#eval processPayment netflixJanuaryPayment recordedPayments

#eval processPayment
  { recurringExpenseId := 2
    dueDate := { year := 2027, month := 3, day := 31 }
    anchorDay := 31
    amount := 0 }
  recordedPayments

theorem processing_invalid_payment_preserves_list
    (payment : RecurringPayment)
    (payments : List RecurringPayment)
    (h : validRecurringPayment payment = false) :
    processPayment payment payments = payments := by
  unfold processPayment
  simp [h]

theorem processing_valid_new_payment_adds_it
    (payment : RecurringPayment)
    (payments : List RecurringPayment)
    (hValid : validRecurringPayment payment = true)
    (hNew : paymentAlreadyRecorded payment payments = false) :
    processPayment payment payments = payment :: payments := by
  unfold processPayment
  simp [hValid, recording_new_payment_adds_it payment payments hNew]

theorem processing_valid_existing_payment_preserves_list
    (payment : RecurringPayment)
    (payments : List RecurringPayment)
    (hValid : validRecurringPayment payment = true)
    (hRecorded : paymentAlreadyRecorded payment payments = true) :
    processPayment payment payments = payments := by
  unfold processPayment
  simp [hValid, recording_existing_payment_preserves_list payment payments hRecorded]


-- ==========================================
-- 22. PRESERVING EXISTING PAYMENT RECORDS
-- ==========================================

theorem processing_invalid_payment_preserves_existing_entries
    (payment : RecurringPayment)
    (payments : List RecurringPayment)
    (hInvalid : validRecurringPayment payment = false)
    (existing : RecurringPayment)
    (hExisting : existing ∈ payments) :
    existing ∈ processPayment payment payments := by
  rw [processing_invalid_payment_preserves_list payment payments hInvalid]
  exact hExisting

theorem processing_valid_new_payment_preserves_existing_entries
    (payment : RecurringPayment)
    (payments : List RecurringPayment)
    (hValid : validRecurringPayment payment = true)
    (hNew : paymentAlreadyRecorded payment payments = false)
    (existing : RecurringPayment)
    (hExisting : existing ∈ payments) :
    existing ∈ processPayment payment payments := by
  rw [processing_valid_new_payment_adds_it payment payments hValid hNew]
  simp
  exact Or.inr hExisting

theorem processing_valid_existing_payment_preserves_existing_entries
    (payment : RecurringPayment)
    (payments : List RecurringPayment)
    (hValid : validRecurringPayment payment = true)
    (hRecorded : paymentAlreadyRecorded payment payments = true)
    (existing : RecurringPayment)
    (hExisting : existing ∈ payments) :
    existing ∈ processPayment payment payments := by
  rw [processing_valid_existing_payment_preserves_list
    payment payments hValid hRecorded]
  exact hExisting


-- ==========================================
-- 23. PAYMENT COUNT AND SCHEDULE INTEGRITY
-- ==========================================

theorem processed_new_payment_is_recorded
    (payment : RecurringPayment)
    (payments : List RecurringPayment)
    (hValid : validRecurringPayment payment = true)
    (hNew : paymentAlreadyRecorded payment payments = false) :
    paymentAlreadyRecorded payment
      (processPayment payment payments) = true := by
  rw [processing_valid_new_payment_adds_it
    payment payments hValid hNew]
  apply payment_in_list_is_detected
  simp

theorem processing_existing_payment_preserves_count
    (payment : RecurringPayment)
    (payments : List RecurringPayment)
    (hValid : validRecurringPayment payment = true)
    (hRecorded : paymentAlreadyRecorded payment payments = true) :
    (processPayment payment payments).length = payments.length := by
  rw [processing_valid_existing_payment_preserves_list
    payment payments hValid hRecorded]

theorem processing_new_payment_increases_count
    (payment : RecurringPayment)
    (payments : List RecurringPayment)
    (hValid : validRecurringPayment payment = true)
    (hNew : paymentAlreadyRecorded payment payments = false) :
    (processPayment payment payments).length = payments.length + 1 := by
  rw [processing_valid_new_payment_adds_it
    payment payments hValid hNew]
  simp


-- ==========================================
-- 24. PAYMENT PROCESSING IDEMPOTENCY
-- ==========================================

theorem processing_payment_twice_is_idempotent
    (payment : RecurringPayment)
    (payments : List RecurringPayment) :
    processPayment payment
      (processPayment payment payments) =
    processPayment payment payments := by
  unfold processPayment
  by_cases hValid : validRecurringPayment payment = true
  · simp only [if_pos hValid]
    by_cases hRecorded : paymentAlreadyRecorded payment payments = true
    · simp [recordPayment, hRecorded]
    · have hDetected :
          paymentAlreadyRecorded payment (payment :: payments) = true := by
        simp [paymentAlreadyRecorded, samePaymentSchedule]
      simp [recordPayment, hRecorded, hDetected]
  · simp [hValid]


-- ==========================================
-- 25. PAYMENT PROCESSING PRESERVES RECORDS
-- ==========================================

theorem processing_payment_preserves_existing_records
    (payment existing : RecurringPayment)
    (payments : List RecurringPayment)
    (h : existing ∈ payments) :
    existing ∈ processPayment payment payments := by
  unfold processPayment
  by_cases hValid : validRecurringPayment payment = true
  · simp only [if_pos hValid]
    unfold recordPayment
    by_cases hRecorded : paymentAlreadyRecorded payment payments = true
    · simp [hRecorded, h]
    · simp [hRecorded, h]
  · simp [hValid, h]


-- ==========================================
-- 26. INVALID PAYMENT PRESERVES PAYMENT COUNT
-- ==========================================

theorem processing_invalid_payment_preserves_count
    (payment : RecurringPayment)
    (payments : List RecurringPayment)
    (hInvalid : validRecurringPayment payment = false) :
    (processPayment payment payments).length = payments.length := by
  unfold processPayment
  simp [hInvalid]


-- ==========================================
-- 28. ADVANCING A RECURRING PAYMENT SCHEDULE
-- ==========================================

def advanceMonthlyPayment
    (payment : RecurringPayment) : RecurringPayment :=
  {
    recurringExpenseId := payment.recurringExpenseId
    dueDate := nextMonthWithAnchor payment.dueDate payment.anchorDay
    anchorDay := payment.anchorDay
    amount := payment.amount
  }


-- ==========================================
-- 29. ADVANCING A MONTHLY PAYMENT PRESERVES ITS EXPENSE ID
-- ==========================================

theorem advancing_monthly_payment_preserves_expense_id
    (payment : RecurringPayment) :
    (advanceMonthlyPayment payment).recurringExpenseId =
      payment.recurringExpenseId := by
  rfl


-- ==========================================
-- 30. ADVANCING A MONTHLY PAYMENT PRESERVES ITS AMOUNT
-- ==========================================

theorem advancing_monthly_payment_preserves_amount
    (payment : RecurringPayment) :
    (advanceMonthlyPayment payment).amount =
      payment.amount := by
  rfl


-- ==========================================
-- 31. ADVANCING A PAYMENT PRESERVES DATE VALIDITY
-- ==========================================

theorem advancing_monthly_payment_preserves_valid_date
    (payment : RecurringPayment)
    (hValid : validCalendarDate payment.dueDate = true)
    (hAnchor : 1 ≤ payment.anchorDay) :
    validCalendarDate (advanceMonthlyPayment payment).dueDate = true := by
  exact next_month_with_anchor_is_valid
    payment.dueDate payment.anchorDay hValid hAnchor


-- ==========================================
-- 32. EXAMPLE OF ADVANCING A MONTHLY PAYMENT
-- ==========================================

def januaryPayment : RecurringPayment :=
  {
    recurringExpenseId := 1
    dueDate := { year := 2027, month := 1, day := 31 }
    anchorDay := 31
    amount := 1500
  }

#eval advanceMonthlyPayment januaryPayment


-- ==========================================
-- 33. LEAP-YEAR MONTHLY PAYMENT EXAMPLE
-- ==========================================

def leapYearPayment : RecurringPayment :=
  {
    recurringExpenseId := 2
    dueDate := { year := 2028, month := 1, day := 31 }
    anchorDay := 31
    amount := 2000
  }

#eval advanceMonthlyPayment leapYearPayment


-- ==========================================
-- 34. ADVANCING A RECURRING PAYMENT MULTIPLE MONTHS
-- ==========================================

def advancePaymentByMonths
    (payment : RecurringPayment)
    (months : Nat) : RecurringPayment :=
  match months with
  | 0 => payment
  | n + 1 => advancePaymentByMonths
      (advanceMonthlyPayment payment) n


-- ==========================================
-- 35. ADVANCING BY ZERO MONTHS PRESERVES THE PAYMENT
-- ==========================================

theorem advancing_payment_by_zero_months
    (payment : RecurringPayment) :
    advancePaymentByMonths payment 0 = payment := by
  rfl


-- ==========================================
-- 36. ADVANCING BY ONE MONTH MATCHES MONTHLY ADVANCEMENT
-- ==========================================

theorem advancing_payment_by_one_month
    (payment : RecurringPayment) :
    advancePaymentByMonths payment 1 =
      advanceMonthlyPayment payment := by
  rfl


-- ==========================================
-- 37. MULTI-MONTH ADVANCEMENT PRESERVES EXPENSE ID
-- ==========================================

theorem advancing_payment_preserves_expense_id
    (payment : RecurringPayment)
    (months : Nat) :
    (advancePaymentByMonths payment months).recurringExpenseId =
      payment.recurringExpenseId := by
  induction months generalizing payment with
  | zero =>
      rfl
  | succ n ih =>
      simp [advancePaymentByMonths, advanceMonthlyPayment, ih]


-- ==========================================
-- 38. MULTI-MONTH ADVANCEMENT PRESERVES PAYMENT AMOUNT
-- ==========================================

theorem advancing_payment_preserves_amount
    (payment : RecurringPayment)
    (months : Nat) :
    (advancePaymentByMonths payment months).amount =
      payment.amount := by
  induction months generalizing payment with
  | zero =>
      rfl
  | succ n ih =>
      simp [advancePaymentByMonths, advanceMonthlyPayment, ih]


-- ==========================================
-- 39. MULTI-MONTH ADVANCEMENT PRESERVES DATE VALIDITY
-- ==========================================

theorem advancing_payment_preserves_valid_date
    (payment : RecurringPayment)
    (months : Nat)
    (hValid : validCalendarDate payment.dueDate = true)
    (hAnchor : 1 ≤ payment.anchorDay) :
    validCalendarDate
      (advancePaymentByMonths payment months).dueDate = true := by
  induction months generalizing payment with
  | zero =>
      exact hValid
  | succ n ih =>
      simp only [advancePaymentByMonths]
      apply ih
      · exact next_month_with_anchor_is_valid
          payment.dueDate payment.anchorDay hValid hAnchor
      · simpa [advanceMonthlyPayment] using hAnchor


-- ==========================================
-- 40. MULTIPLE-MONTH ADVANCEMENT EXAMPLE
-- ==========================================

#eval advancePaymentByMonths januaryPayment 3


-- ==========================================
-- 41. ADVANCING ACROSS A YEAR BOUNDARY
-- ==========================================

def novemberPayment : RecurringPayment :=
  {
    recurringExpenseId := 3
    dueDate := { year := 2027, month := 11, day := 15 }
    anchorDay := 15
    amount := 2500
  }

#eval advancePaymentByMonths novemberPayment 3


-- ==========================================
-- 42. MULTIPLE-MONTH LEAP-YEAR EXAMPLE
-- ==========================================

def novemberEndPayment : RecurringPayment :=
  {
    recurringExpenseId := 4
    dueDate := { year := 2027, month := 11, day := 30 }
    anchorDay := 30
    amount := 3000
  }

#eval advancePaymentByMonths novemberEndPayment 4


-- ==========================================
-- 43. MULTI-MONTH ADVANCEMENT IS ADDITIVE
-- ==========================================

theorem advancing_payment_by_added_months
    (payment : RecurringPayment)
    (m n : Nat) :
    advancePaymentByMonths payment (m + n) =
      advancePaymentByMonths
        (advancePaymentByMonths payment m) n := by
  induction m generalizing payment with
  | zero =>
      simp [advancePaymentByMonths]
  | succ m ih =>
      simp only [Nat.succ_add, advancePaymentByMonths]
      exact ih (advanceMonthlyPayment payment)


-- ==========================================
-- 44. VERIFY ADDITIVE ADVANCEMENT
-- ==========================================

#eval
  advancePaymentByMonths januaryPayment (2 + 3) ==
  advancePaymentByMonths
    (advancePaymentByMonths januaryPayment 2) 3


-- ==========================================
-- 45. ADVANCING A PAYMENT BY ONE YEAR
-- ==========================================

def marchPayment : RecurringPayment :=
  {
    recurringExpenseId := 5
    dueDate := { year := 2027, month := 3, day := 15 }
    anchorDay := 15
    amount := 4000
  }

#eval advancePaymentByMonths marchPayment 12


-- ==========================================
-- 46. END-OF-MONTH ADVANCEMENT OVER A FULL YEAR
-- ==========================================

#eval advancePaymentByMonths januaryPayment 12


-- ==========================================
-- 47. DECEMBER 31 ADVANCEMENT
-- ==========================================

def decemberPayment : RecurringPayment :=
  {
    recurringExpenseId := 6
    dueDate := { year := 2027, month := 12, day := 31 }
    anchorDay := 31
    amount := 5000
  }

#eval advanceMonthlyPayment decemberPayment


-- ==========================================
-- 48. MULTIPLE-MONTH ADVANCEMENT FROM DECEMBER 31
-- ==========================================

#eval advancePaymentByMonths decemberPayment 3


-- ==========================================
-- 49. AUGUST 31 TO SEPTEMBER 30
-- ==========================================

def augustPayment : RecurringPayment :=
  {
    recurringExpenseId := 7
    dueDate := { year := 2027, month := 8, day := 31 }
    anchorDay := 31
    amount := 3500
  }

#eval advanceMonthlyPayment augustPayment



-- ==========================================
-- 50. ADVANCING A CALENDAR DATE BY ONE DAY
-- ==========================================

def nextDay (date : CalendarDate) : CalendarDate :=
  if date.day < daysInMonth date.year date.month then
    {
      year := date.year
      month := date.month
      day := date.day + 1
    }
  else if date.month == 12 then
    {
      year := date.year + 1
      month := 1
      day := 1
    }
  else
    {
      year := date.year
      month := date.month + 1
      day := 1
    }

#eval nextDay { year := 2027, month := 1, day := 31 }
#eval nextDay { year := 2027, month := 2, day := 28 }
#eval nextDay { year := 2028, month := 2, day := 29 }
#eval nextDay { year := 2027, month := 12, day := 31 }


-- ==========================================
-- 51. ADVANCING A DATE BY MULTIPLE DAYS
-- ==========================================

def advanceDateByDays
    (date : CalendarDate) : Nat → CalendarDate
  | 0 => date
  | n + 1 => advanceDateByDays (nextDay date) n

#eval advanceDateByDays { year := 2027, month := 1, day := 1 } 7
#eval advanceDateByDays { year := 2027, month := 1, day := 1 } 14
#eval advanceDateByDays { year := 2027, month := 12, day := 28 } 7



-- ==========================================
-- 52. GENERAL RECURRENCE DATE ADVANCEMENT
-- ==========================================

def advanceRecurrenceDate
    (date : CalendarDate)
    (frequency : RecurrenceFrequency)
    (interval : Nat)
    (anchorDay : Nat) : CalendarDate :=
  match frequency with
  | .weekly =>
      advanceDateByDays date (7 * interval)
  | .biweekly =>
      advanceDateByDays date (14 * interval)
  | .monthly =>
      advancePaymentByMonths
        {
          recurringExpenseId := 0
          dueDate := date
          anchorDay := anchorDay
          amount := 0
        }
        interval |>.dueDate
  | .yearly =>
      advancePaymentByMonths
        {
          recurringExpenseId := 0
          dueDate := date
          anchorDay := anchorDay
          amount := 0
        }
        (12 * interval) |>.dueDate

#eval advanceRecurrenceDate
  { year := 2027, month := 1, day := 1 } .weekly 1 1

#eval advanceRecurrenceDate
  { year := 2027, month := 1, day := 1 } .biweekly 1 1

#eval advanceRecurrenceDate
  { year := 2027, month := 1, day := 31 } .monthly 1 31

#eval advanceRecurrenceDate
  { year := 2027, month := 2, day := 28 } .yearly 1 28

#eval advanceRecurrenceDate
  { year := 2027, month := 1, day := 31 } .yearly 1 31



-- ==========================================
-- 53. SAFE RECURRENCE DATE ADVANCEMENT
-- ==========================================

def safeAdvanceRecurrenceDate
    (date : CalendarDate)
    (frequency : RecurrenceFrequency)
    (interval : Nat)
    (anchorDay : Nat) : Option CalendarDate :=
  if interval == 0 then
    none
  else if validCalendarDate date == false then
    none
  else if anchorDay == 0 then
    none
  else
    some (advanceRecurrenceDate date frequency interval anchorDay)

#eval safeAdvanceRecurrenceDate
  { year := 2027, month := 1, day := 1 } .weekly 1 1

#eval safeAdvanceRecurrenceDate
  { year := 2027, month := 1, day := 1 } .biweekly 1 1

#eval safeAdvanceRecurrenceDate
  { year := 2027, month := 1, day := 31 } .monthly 1 31

#eval safeAdvanceRecurrenceDate
  { year := 2027, month := 1, day := 31 } .yearly 1 31

-- Invalid interval
#eval safeAdvanceRecurrenceDate
  { year := 2027, month := 1, day := 1 } .weekly 0 1

-- Invalid starting date
#eval safeAdvanceRecurrenceDate
  { year := 2027, month := 2, day := 30 } .monthly 1 30

-- Invalid anchor day
#eval safeAdvanceRecurrenceDate
  { year := 2027, month := 1, day := 1 } .monthly 1 0



-- ==========================================
-- 54. ZERO INTERVAL IS REJECTED
-- ==========================================

theorem safe_advancement_rejects_zero_interval
    (date : CalendarDate)
    (frequency : RecurrenceFrequency)
    (anchorDay : Nat) :
    safeAdvanceRecurrenceDate date frequency 0 anchorDay = none := by
  simp [safeAdvanceRecurrenceDate]

-- ==========================================
-- 55. INVALID DATES ARE REJECTED
-- ==========================================

theorem safe_advancement_rejects_invalid_date
    (date : CalendarDate)
    (frequency : RecurrenceFrequency)
    (interval anchorDay : Nat)
    (hInvalid : validCalendarDate date = false) :
    safeAdvanceRecurrenceDate date frequency interval anchorDay = none := by
  simp [safeAdvanceRecurrenceDate, hInvalid]


-- ==========================================
-- 56. ZERO ANCHOR DAY IS REJECTED
-- ==========================================

theorem safe_advancement_rejects_zero_anchor
    (date : CalendarDate)
    (frequency : RecurrenceFrequency)
    (interval : Nat) :
    safeAdvanceRecurrenceDate date frequency interval 0 = none := by
  simp [safeAdvanceRecurrenceDate]


-- ==========================================
-- 57. VALID DATE HAS A VALID MONTH
-- ==========================================

theorem valid_date_month_in_range
    (date : CalendarDate)
    (h : validCalendarDate date = true) :
    date.month ≥ 1 ∧ date.month ≤ 12 := by
  simp [validCalendarDate] at h
  exact h.1.1


-- ==========================================
-- 58. VALID DATE HAS A VALID DAY
-- ==========================================

theorem valid_date_day_in_range
    (date : CalendarDate)
    (h : validCalendarDate date = true) :
    date.day ≥ 1 ∧ date.day ≤ daysInMonth date.year date.month := by
  simp [validCalendarDate] at h
  exact ⟨h.1.2, h.2⟩


-- ==========================================
-- 59. ADVANCING ZERO DAYS PRESERVES DATE
-- ==========================================

theorem advancing_zero_days_preserves_date
    (date : CalendarDate) :
    advanceDateByDays date 0 = date := by
  rfl


-- ==========================================
-- 60. ADVANCING DAYS ONE STEP AT A TIME
-- ==========================================

theorem advancing_days_one_step
    (date : CalendarDate)
    (n : Nat) :
    advanceDateByDays date (n + 1) =
      advanceDateByDays (nextDay date) n := by
  rfl


-- ==========================================
-- 61. ADVANCING ZERO MONTHS PRESERVES PAYMENT
-- ==========================================

theorem advancing_zero_months_preserves_payment
    (payment : RecurringPayment) :
    advancePaymentByMonths payment 0 = payment := by
  rfl


-- ==========================================
-- 62. ZERO RECURRENCE INTERVAL PRESERVES DATE
-- ==========================================

theorem zero_recurrence_interval_preserves_date
    (date : CalendarDate)
    (frequency : RecurrenceFrequency)
    (anchorDay : Nat) :
    advanceRecurrenceDate date frequency 0 anchorDay = date := by
  cases frequency <;>
    simp [advanceRecurrenceDate, advanceDateByDays,
      advancePaymentByMonths]


-- ==========================================
-- 63. WEEKLY RECURRENCE ADVANCES SEVEN DAYS
-- ==========================================

theorem weekly_recurrence_advances_seven_days
    (date : CalendarDate)
    (interval anchorDay : Nat) :
    advanceRecurrenceDate date .weekly interval anchorDay =
      advanceDateByDays date (7 * interval) := by
  rfl


-- ==========================================
-- 64. BIWEEKLY RECURRENCE ADVANCES FOURTEEN DAYS
-- ==========================================

theorem biweekly_recurrence_advances_fourteen_days
    (date : CalendarDate)
    (interval anchorDay : Nat) :
    advanceRecurrenceDate date .biweekly interval anchorDay =
      advanceDateByDays date (14 * interval) := by
  rfl


-- ==========================================
-- 65. SAFE ADVANCEMENT ACCEPTS VALID INPUTS
-- ==========================================

theorem safe_advancement_accepts_valid_inputs
    (date : CalendarDate)
    (frequency : RecurrenceFrequency)
    (interval anchorDay : Nat)
    (hInterval : (interval == 0) = false)
    (hValid : validCalendarDate date = true)
    (hAnchor : (anchorDay == 0) = false) :
    safeAdvanceRecurrenceDate date frequency interval anchorDay =
      some (advanceRecurrenceDate date frequency interval anchorDay) := by
  simp [safeAdvanceRecurrenceDate, hInterval, hValid, hAnchor]


-- ==========================================
-- 66. SAFE ADVANCEMENT RETURNS A RESULT
-- ==========================================

theorem safe_advancement_returns_some
    (date : CalendarDate)
    (frequency : RecurrenceFrequency)
    (interval anchorDay : Nat)
    (hInterval : (interval == 0) = false)
    (hValid : validCalendarDate date = true)
    (hAnchor : (anchorDay == 0) = false) :
    ∃ result,
      safeAdvanceRecurrenceDate date frequency interval anchorDay =
        some result := by
  exact ⟨advanceRecurrenceDate date frequency interval anchorDay,
    safe_advancement_accepts_valid_inputs
      date frequency interval anchorDay hInterval hValid hAnchor⟩


-- ==========================================
-- 67. WEEKLY RECURRENCE EXAMPLE
-- ==========================================

#eval advanceRecurrenceDate
  { year := 2027, month := 1, day := 1 } .weekly 4 1


-- ==========================================
-- 68. BIWEEKLY RECURRENCE EXAMPLE
-- ==========================================

#eval advanceRecurrenceDate
  { year := 2027, month := 1, day := 1 } .biweekly 4 1


-- ==========================================
-- 69. MONTHLY RECURRENCE EXAMPLE
-- ==========================================

#eval advanceRecurrenceDate
  { year := 2027, month := 1, day := 31 } .monthly 3 31


-- ==========================================
-- 70. YEARLY RECURRENCE EXAMPLE
-- ==========================================

#eval advanceRecurrenceDate
  { year := 2028, month := 2, day := 29 } .yearly 1 29


-- ==========================================
-- 71. CREATE A PAYMENT FROM A RECURRING EXPENSE
-- ==========================================

def createPaymentFromExpense
    (expense : RecurringExpense)
    (expenseId : Nat)
    (dueDate : CalendarDate)
    (anchorDay : Nat) : RecurringPayment :=
  {
    recurringExpenseId := expenseId
    dueDate := dueDate
    anchorDay := anchorDay
    amount := expense.amount
  }


-- ==========================================
-- 72. CREATED PAYMENT PRESERVES EXPENSE ID
-- ==========================================

theorem created_payment_preserves_expense_id
    (expense : RecurringExpense)
    (expenseId : Nat)
    (dueDate : CalendarDate)
    (anchorDay : Nat) :
    (createPaymentFromExpense expense expenseId dueDate anchorDay).recurringExpenseId
      = expenseId := by
  rfl


-- ==========================================
-- 73. CREATED PAYMENT PRESERVES EXPENSE AMOUNT
-- ==========================================

theorem created_payment_preserves_expense_amount
    (expense : RecurringExpense)
    (expenseId : Nat)
    (dueDate : CalendarDate)
    (anchorDay : Nat) :
    (createPaymentFromExpense expense expenseId dueDate anchorDay).amount
      = expense.amount := by
  rfl


-- ==========================================
-- 74. PAYMENT MATCHES ITS RECURRING EXPENSE
-- ==========================================

def paymentMatchesExpense
    (expense : RecurringExpense)
    (expenseId : Nat)
    (payment : RecurringPayment) : Bool :=
  payment.recurringExpenseId == expenseId &&
  payment.amount == expense.amount


-- ==========================================
-- 75. CREATED PAYMENT MATCHES ITS EXPENSE
-- ==========================================

theorem created_payment_matches_expense
    (expense : RecurringExpense)
    (expenseId : Nat)
    (dueDate : CalendarDate)
    (anchorDay : Nat) :
    paymentMatchesExpense expense expenseId
      (createPaymentFromExpense expense expenseId dueDate anchorDay) = true := by
  simp [paymentMatchesExpense, createPaymentFromExpense]


-- ==========================================
-- 76. MONTHLY ADVANCEMENT PRESERVES EXPENSE MATCH
-- ==========================================

theorem monthly_advancement_preserves_expense_match
    (expense : RecurringExpense)
    (expenseId : Nat)
    (payment : RecurringPayment)
    (h : paymentMatchesExpense expense expenseId payment = true) :
    paymentMatchesExpense expense expenseId
      (advanceMonthlyPayment payment) = true := by
  simp [paymentMatchesExpense, advanceMonthlyPayment] at *
  exact h

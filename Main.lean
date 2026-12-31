import BudgetEngine

def main : IO Unit := do
  IO.println "Lean Budget Engine"
  IO.println "------------------"
  IO.println "Total expenses:"

  let expenses := [2500, 1500, 3000]
  IO.println s!"{totalExpenses expenses}"

  IO.println "Monthly recurring expense:"
  IO.println s!"{netflixJanuaryPayment.amount}"
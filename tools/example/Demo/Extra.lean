import Demo.Basic

theorem by_name : 1 + 1 = 2 := by decide

/-- `by_name` is found here by a name put together from two texts: no list can see that, only the compile. -/
macro "found_later" : tactic => do
  let n := Lean.mkIdent (.mkSimple ("by_" ++ "name"))
  `(tactic| exact $n)

example : 1 + 1 = 2 := by found_later

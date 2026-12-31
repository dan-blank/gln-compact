import Results.Clauses.LFunctions.Growth.SelbergClassDefs
import Results.Clauses.LFunctions.GrandRiemannHypothesis.Steps


namespace MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles

def OrderLtOne (f : ℂ → ℂ) : Prop := ∃ δ K : ℝ, 0 < δ ∧ ∀ s, 1 ≤ ‖s‖ → ‖f s‖ ≤ K * Real.exp (‖s‖ ^ (1 - δ))

def St_zeros : Prop := ∀ f : ℂ → ℂ, Differentiable ℂ f → f ≠ 0 → (∀ N : ℕ, BoundedInStrips fun s => s ^ N * f s) →
  (OrderLeOne f → {s | f s = 0}.Infinite) ∧ ¬OrderLtOne f

end MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles

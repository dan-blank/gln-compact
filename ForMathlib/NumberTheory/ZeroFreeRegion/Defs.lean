import ForMathlib.Complements

open Complex Set
open scoped ArithmeticFunction.vonMangoldt

namespace Science.ZeroFreeRegion

structure IsLFunction (θ A D Q : ℝ) (δ : ℕ) (E : ℂ → ℂ) (b : ℕ → ℂ) : Prop where
  one_le : 1 ≤ Q
  delta_le : δ ≤ 1
  analytic : AnalyticOnNhd ℂ E {s | θ < s.re}
  growth : ∀ s : ℂ, θ < s.re → s.re ≤ 2 → ‖E s‖ ≤ (Q * (|s.im| + 2)) ^ A
  coeff : ∀ n, ‖b n‖ ≤ D * Λ n
  eq_exp : ∀ s : ℂ, 1 < s.re →
    E s = (s - 1) ^ δ * exp (LSeries (fun n => b n / (Real.log n : ℂ)) s)

end Science.ZeroFreeRegion

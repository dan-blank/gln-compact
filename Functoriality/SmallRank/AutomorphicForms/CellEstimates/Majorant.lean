import Mathlib
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
import Functoriality.SmallRank.AutomorphicForms.WeilRepresentation.HeisenbergAction
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ}

theorem final_a {a b CA CB c Λ x y M₁ M₂ M b₁ b₂ b'' ς : ℝ} (hΛ : 1 ≤ Λ) (hx : 1 ≤ x) (hy : 0 ≤ y)
    (hCB : 0 ≤ CB) (hc : 0 ≤ c) (h1 : M₁ ≤ M) (h2 : M₂ ≤ M) (h3 : b₁ ≤ b'') (h4 : b₂ ≤ b'')
    (ha : a ≤ CA * Λ ^ M₁ * x ^ (b₁ - ς)) (hb : b ≤ c * y * (CB * Λ ^ M₂ * x ^ b₂)) :
    a + b ≤ (|CA| + CB * (1 + c)) * Λ ^ M * (x ^ b'' * (y + x ^ (-ς))) := by
  have e1 : Λ ^ M₁ ≤ Λ ^ M := Real.rpow_le_rpow_of_exponent_le hΛ h1
  have e2 : Λ ^ M₂ ≤ Λ ^ M := Real.rpow_le_rpow_of_exponent_le hΛ h2
  have e3 : x ^ (b₁ - ς) ≤ x ^ b'' * x ^ (-ς) := by
    rw [← Real.rpow_add (by linarith)]; exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have e4 : x ^ b₂ ≤ x ^ b'' := Real.rpow_le_rpow_of_exponent_le hx h4
  have ha' : a ≤ |CA| * Λ ^ M * (x ^ b'' * x ^ (-ς)) := ha.trans (by gcongr; exact le_abs_self _)
  have hb' : b ≤ c * y * (CB * Λ ^ M * x ^ b'') := hb.trans (by gcongr)
  have p1 : 0 ≤ Λ ^ M := by positivity
  have p2 : 0 ≤ x ^ b'' := by positivity
  have p3 : 0 ≤ x ^ (-ς) := by positivity
  have p4 := abs_nonneg CA
  have : (|CA| + CB * (1 + c)) * Λ ^ M * (x ^ b'' * (y + x ^ (-ς))) =
    |CA| * Λ ^ M * (x ^ b'' * x ^ (-ς)) + c * y * (CB * Λ ^ M * x ^ b'') +
      Λ ^ M * x ^ b'' * (|CA| * y + CB * y + CB * (1 + c) * x ^ (-ς)) := by ring
  have p5 : 0 ≤ Λ ^ M * x ^ b'' * (|CA| * y + CB * y + CB * (1 + c) * x ^ (-ς)) := by positivity
  linarith

theorem final_b {CA CB c Λ x M₂ M b₂ b'' : ℝ} (hΛ : 1 ≤ Λ) (hx : 1 ≤ x)
    (hCB : 0 ≤ CB) (hc : 0 ≤ c) (h2 : M₂ ≤ M) (h4 : b₂ ≤ b'') :
    CB * Λ ^ M₂ * x ^ b₂ ≤ (|CA| + CB * (1 + c)) * Λ ^ M * x ^ b'' := by
  have e2 : Λ ^ M₂ ≤ Λ ^ M := Real.rpow_le_rpow_of_exponent_le hΛ h2
  have e4 : x ^ b₂ ≤ x ^ b'' := Real.rpow_le_rpow_of_exponent_le hx h4
  have : CB ≤ |CA| + CB * (1 + c) := by nlinarith [abs_nonneg CA]
  gcongr

end CellEstimates
end
end

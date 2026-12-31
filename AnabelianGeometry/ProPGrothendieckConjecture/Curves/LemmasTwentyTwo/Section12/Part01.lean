import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section12.Lemmas
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section18.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.V.L
open IntermediateField Polynomial ProPGrothendieck.AbsoluteGenusZero IsUltrametricDist ProPGrothendieck.CurveTowers.R
open ProPGrothendieck.CurveTowers.T.R hiding NegativePowerCoeff HasInverseSquareLead DerivativeHasNegativePowerLead NonPowerAuxiliaryStatement C2 NonPowerTermRamifies
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (Qb p)} {E b n d i M A κ : ℕ} {ϖ β ω t w : Qb p} {Ψ a P : (Qb p)[X]} {R : Set (Qb p)} {γ l ε : ℝ}
theorem vc_ap (ω1 : ‖ω‖ = 1) (t1 : ‖t‖ ≤ 1) {k : ℝ} (h : ∀ m : ℕ, ‖P.coeff m‖ ≤ 1 ∧ ((m + k) * l ≤ 1 → ValuationAtLeast₂ (P.coeff m - t * PowerCoeff ω κ m) γ)) (m : ℕ) :
    ‖(P - C t * (C ω + X) ^ κ).coeff m‖ ≤ 1 ∧ ((m + k) * l ≤ 1 → ValuationAtLeast₂ ((P - C t * (C ω + X) ^ κ).coeff m) γ) := by
  rw [coeff_sub, coeff_C_mul]; exact ⟨r2_sub (h m).1 (r2_mul t1 (norm_powerCoeff_le_one ω1 κ m)), (h m).2⟩
end
end ProPGrothendieck.CurveTowers.V.L

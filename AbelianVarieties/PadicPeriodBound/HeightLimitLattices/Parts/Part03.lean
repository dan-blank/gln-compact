import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.UniformVariables.NearUniformAgreement
import AbcConjecture.Foundations.JetTheory.PowerMap
import AbcConjecture.Foundations.JetTheory.DenseCore
import AbcConjecture.Foundations.JetTheory.BandCurves
import AbcConjecture.Foundations.HarderNarasimhan.SectionSpans.Spans

open MeasureTheory Set
open scoped NNReal
noncomputable section
namespace HeightLimitLattices.Nm
open AbcFoundations HCone AbcFoundations.JetTheory AbcFoundations.HarderNarasimhan
variable {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} (Kb p)}

theorem hR_lip (N : Finset (OnePoint (ZMod p))) (z z' : OnePoint (ZMod p) → M.F) (s) {c : ℝ}
    (h : ∀ v ∈ N, dist (z v) (z' v) ≤ c) : dist (hR p N z s) (hR p N z' s) ≤ N.card * c := by
  refine (hInf_lip p _ _ _ _).trans ?_
  rw [Finset.sum_map, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun v hv => ?_
  rw [Function.leftInverse_invFun (rat p).injective]
  exact h v hv

end HeightLimitLattices.Nm

import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open ProPGrothendieck.CurveTowers.A.H
open scoped Pointwise
variable {p : ℕ} {X : CurveTowers.S.CharPTower p} {t : X.E} (U : Subgroup X.F)
variable {U}
theorem place_smul_of_place {W : ValuationSubring X.E} (w : IsPlaceTrivialOnConstants X.k W) (γ : X.F) : IsPlaceTrivialOnConstants X.k (γ • W) := ⟨fun o => w.1 (top_unique fun _ _ => ValuationSubring.smul_mem_pointwise_smul_iff.1 (o.ge trivial)), fun _ o =>
  ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.2 (w.2 _ (o.algHom (MulSemiringAction.toAlgHom X.k X.E γ⁻¹)))⟩
variable (pa : ∀ W, IsPlaceTrivialOnConstants X.k W → (∃ s, X.IsParameterAtPlace W s ∧ W.valuation (t / X.d s) = 1) ∧ (∀ a ∈ W, X.d a / t ∈ W) ∧ ∀ a ≠ 0, ∃ n, HasOrderAt₂ X W a n) {W : ValuationSubring X.E} (w : IsPlaceTrivialOnConstants X.k W)
include pa w
omit w
end ProPGrothendieck.CurveTowers.A.P

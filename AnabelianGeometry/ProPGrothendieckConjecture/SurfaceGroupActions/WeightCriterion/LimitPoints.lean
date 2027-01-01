import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups
import AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles Filter
open scoped Pointwise Matrix
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {s : X.Au} {t : X.Ω}
theorem au_inv_apply_apply (s : X.Au) (z : X.Ω) : s⁻¹ (s z) = z := s.symm_apply_apply z
theorem apply_inv_apply_self (s : X.Au) (z : X.Ω) : s (s⁻¹ z) = z := s.apply_symm_apply z
theorem conj_mem_fx_iff {T T' : Set X.Ω} (h : ∀ z, s z ∈ T' ↔ z ∈ T) {γ : X.Au} : s * γ * s⁻¹ ∈ X.PointwiseFixingSubgroup T' ↔ γ ∈ X.PointwiseFixingSubgroup T := by
  rw [mem_Fx_iff_forall_apply_eq, mem_Fx_iff_forall_apply_eq, s.surjective.forall]
  simp only [h, AlgEquiv.mul_apply, au_inv_apply_apply, s.injective.eq_iff]
theorem au_conj_surjective (s : X.Au) : Function.Surjective fun γ : X.Au => s * γ * s⁻¹ := (MulAut.conj s).surjective
theorem conj_smul_smul_eq_iff (s γ : X.Au) (V W : X.ValuationRings) : (s * γ * s⁻¹) • s • V = s • W ↔ γ • V = W := by
  rw [mul_smul, mul_smul, inv_smul_smul, smul_left_cancel_iff]
theorem smul_valuation_apply_le_iff {V : X.ValuationRings} {f g : X.Ω} : (s • V).valuation (s f) ≤ (s • V).valuation (s g) ↔ V.valuation f ≤ V.valuation g := by
  simp only [ValuationSubring.valuation_le_iff, Subtype.exists, exists_prop, s.surjective.exists (p := fun a => a ∈ s • V ∧ _), apply_mem_smul_valuationSubring_iff, ← map_mul, s.injective.eq_iff]
theorem smul_valuation_apply_eq_iff {V : X.ValuationRings} {f g : X.Ω} : (s • V).valuation (s f) = (s • V).valuation (s g) ↔ V.valuation f = V.valuation g := by
  simp only [le_antisymm_iff, smul_valuation_apply_le_iff]
theorem pl_smul_iff {V : X.ValuationRings} : IsPlaceTrivialOnConstants ℚ_[p] (s • V) ↔ IsPlaceTrivialOnConstants ℚ_[p] V := ⟨fun h => by simpa using Pl_smul_valuationSubring h s⁻¹, fun h => Pl_smul_valuationSubring h s⟩
theorem ev_smul_eq_res_ev (hs : s t = t) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (m : t ∈ V) : X.ev (s • V) t = X.res s (X.ev V t) := by
  rw [← ev_smul_apply_eq_res_ev v s m, hs]
theorem mem_smul_iff_of_fixed (hs : s t = t) {V : X.ValuationRings} : t ∈ s • V ↔ t ∈ V := by conv_lhs => rw [← hs, apply_mem_smul_valuationSubring_iff]
theorem uniformizer_smul_apply_iff {T T' : Set X.Ω} (h : ∀ z, s z ∈ T' ↔ z ∈ T) {V : X.ValuationRings} {u : X.Ω} : IsUniformiserIn X T' (s • V) (s u) ↔ IsUniformiserIn X T V u := by
  simp only [IsUniformiserIn, s.surjective.forall (p := fun w => w ∈ T' → _), h, valuation_smul_apply_lt_one_iff, smul_valuation_apply_le_iff]
def tsK (M : Set X.Ω) (R : X.ValuationRings → Prop) (γ : X.PointwiseFixingSubgroup M) : Prop := ∀ N : Subgroup (X.PointwiseFixingSubgroup M), N.Normal → (∃ S : Set X.Ω, S.Finite ∧ (X.PointwiseFixingSubgroup S).subgroupOf _ ≤ N) → (∃ j, N.index = p ^ j) →
    (∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → R V → ∀ s : X.PointwiseFixingSubgroup M, s.1 • V = V → s ∈ N) → γ ∈ N
end ProPGrothendieck.SurfaceActionWeightCriterion

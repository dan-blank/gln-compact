import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.ResidueFieldAction

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Pointwise Classical
theorem gs_comap_of_fixed {k L : Type} [Field k] [Field L] [Algebra k L] {O : ValuationSubring k} {x : L} {R : ValuationSubring L} (τ : L ≃+* L) (σ : k → k)
    (h : ∀ a, τ (algebraMap k L a) = algebraMap k L (σ a)) (o : ∀ a, σ a ∈ O ↔ a ∈ O) (hx : τ x = x) (g : LiesOverGaussPoint O x R) : LiesOverGaussPoint O x (R.comap τ.toRingHom) := by
  have m : ∀ z, z ∈ R.comap τ.toRingHom ↔ τ z ∈ R := fun _ => Iff.rfl
  refine ⟨fun a => by rw [m, h, g.1, o], fun a ha => ?_⟩
  rw [valuation_eq_one_iff_mem_and_ne_zero_and_inv_mem, m, m, map_inv₀, ← map_eq_zero_iff τ τ.injective, ← valuation_eq_one_iff_mem_and_ne_zero_and_inv_mem, map_sub, hx, h]
  exact g.2 _ ((o a).2 ha)
end ProPGrothendieck.CurveFamilyReduction

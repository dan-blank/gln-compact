import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.Norm
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.DiscTree
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ConstantReduction

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open scoped Classical
theorem isResidueMap_residue {K : Type} [Field K] (O : ValuationSubring K) :
    IsResidueMap₂ O fun a => if h : a ∈ O then IsLocalRing.residue O ⟨a, h⟩ else 0 where
  add a ha b hb := by rw [dif_pos ha, dif_pos hb, dif_pos (add_mem ha hb), ← map_add]; rfl
  mul a ha b hb := by rw [dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb), ← map_mul]; rfl
  ker a ha := by rw [dif_pos ha, IsLocalRing.residue_eq_zero_iff]; exact O.valuation_lt_one_iff _
  sur y := by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    exact ⟨a, a.2, dif_pos a.2⟩
theorem isAlgClosed_of_isResidueMap {K k : Type} [Field K] [Field k] [IsAlgClosed K] {O : ValuationSubring K} {π : K → k} (h : IsResidueMap₂ O π) : IsAlgClosed k := by
  refine IsAlgClosed.of_exists_root _ fun p hp hi => ?_
  obtain ⟨P, rfl, hd, hP⟩ := lifts_and_degree_eq_and_monic ((mem_lifts p).2 (map_surjective _ h.hom_surjective p)) hp
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_aeval_eq_zero K P (hd ▸ (degree_pos_of_irreducible hi).ne')
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral O r from ⟨P, hP, hr⟩)
  refine ⟨h.hom a, ?_⟩
  rw [aeval_algebraMap_apply_eq_algebraMap_eval] at hr
  rw [eval_map_apply, show P.eval a = 0 from Subtype.ext hr, map_zero]
theorem charZero_of_isResidueMap {K k : Type} [Field K] [Field k] [CharZero K] {O : ValuationSubring K} {π : K → k} (h : IsResidueMap₂ O π)
    (hn : ∀ n : ℕ, (n : K)⁻¹ ∈ O) : CharZero k := by
  refine charZero_of_inj_zero fun n e => by_contra fun n0 => ?_
  have := h.mul _ (natCast_mem O n) _ (hn n)
  rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 n0), h.one, h.nat, e, zero_mul] at this
  exact one_ne_zero this
end ProPGrothendieck.NodalCurveReduction

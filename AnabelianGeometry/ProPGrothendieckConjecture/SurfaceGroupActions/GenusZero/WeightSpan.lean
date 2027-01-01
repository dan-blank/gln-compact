import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicCurveGroup
import AnabelianGeometry.ProPGrothendieckConjecture.GenusZeroStatement
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.BasePoint
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.SumOfConjugates
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.TransformationFormula

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom EventuallyMatrixRelation exists_isZeroExtendedHom_restrict exists_gl_columns_mem_of_span_top ho_conj_eq_of_inv_mul_mem conjugateSum ho_conjugateSum_and_conj_invariant galois_smul_eq_galoisExtendCompletion map_pow_eq_nsmul_of_additive_on_subgroup map_one_eq_zero_of_additive_on_subgroup invariantHomomorphismsExtend_holds)
open scoped Classical

theorem exists_diagonal_of_mul_self_eq_neg {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (Θ : Matrix ι ι K) (h : Θ * Θ = -Θ) :
    ∃ (w : ι → ℤ) (P : GL ι K), (∀ i, w i = 0 ∨ w i = -1) ∧ Θ * P.1 = P.1 * diagonal (fun i => (w i : K)) := by
  obtain ⟨P, hP⟩ := exists_gl_columns_mem_of_span_top {u : ι → K | ∃ k : ℤ, (k = 0 ∨ k = -1) ∧ Θ *ᵥ u = (k : K) • u} (by
    intro c _
    have ec : c = (-(Θ *ᵥ c)) + (c + Θ *ᵥ c) := by abel
    rw [ec]
    refine Submodule.add_mem _ (Submodule.subset_span ⟨-1, Or.inr rfl, ?_⟩) (Submodule.subset_span ⟨0, Or.inl rfl, ?_⟩)
    · rw [mulVec_neg, mulVec_mulVec, h, neg_mulVec, neg_neg]; simp
    · rw [mulVec_add, mulVec_mulVec, h, neg_mulVec]; simp)
  choose w hw e using hP
  refine ⟨w, P, hw, ?_⟩
  ext k i
  rw [mul_diagonal, mul_comm]
  exact congrFun (e i) k

end ProPGrothendieck.SurfaceGroupOuterActions.K

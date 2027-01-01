import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicCurveGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.PeriodMatrix
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.QuotientActionSubgroup
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ConstantsQuadraticExtension
import AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.GaloisPlacesAbove
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.OpenSubgroups

noncomputable section
namespace ProPGrothendieck.NodalFibres
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Pointwise
theorem exists_curve_fixing_eq_open_subgroup {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} (ht : Transcendental (Qb p) t) (H : Subgroup X.Au) {T : Set X.Ω} (hT : T.Finite)
    (h1 : X.PointwiseFixingSubgroup T ≤ H) (h2 : ∀ s ∈ H, s t = t) : ∃ k : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] k ∧ ∃ M : IntermediateField k X.Ω,
      Cv M ∅ ∧ t ∈ M ∧ X.PointwiseFixingSubgroup M = H := by
  have ht' : Transcendental ℚ_[p] t := fun a => ht (a.tower_top _)
  have d : Algebra.trdeg ℚ_[p] X.Ω = 1 := by rw [← trdeg_add_eq ℚ_[p] (Qb p), trdeg_eq_zero (R := ℚ_[p]), zero_add, X.dim]
  have m := mem_adjoin_simple_self ℚ_[p] t
  have cv : Cv ℚ_[p]⟮t⟯ ∅ := ⟨fg_adjoin_of_finite (by simp), (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d _ m ht').1, algebraicClosure_adjoin_transcendental_eq_bot ht', (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d _ m ht').2, Set.finite_empty⟩
  have := cv.2.2.2.1
  have : CharZero ℚ_[p]⟮t⟯ := charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective
  have := isGalois_of_isAlgClosed_charZero ℚ_[p]⟮t⟯ X.Ω
  let i : (X.Ω ≃ₐ[ℚ_[p]⟮t⟯] X.Ω) →* X.Au := (X.PointwiseFixingSubgroup _).subtype.comp (galEquivFixingSubgroup ℚ_[p]⟮t⟯).toMonoidHom
  obtain ⟨k, fd, M, ι, hι, hM, e⟩ := TowerLevels₃.exists_curve_fixed_by_open_subgroup (κ := Qb p) cv (H.comap i) (Subgroup.isOpen_of_mem_nhds _ (g := 1)
    (Filter.mem_of_superset ((isOpen_setOf_fixes_of_finite hT).mem_nhds fun _ _ => rfl) fun s hs => h1 (mem_pointwiseFixer_iff.2 hs)))
  have tM : t ∈ M := by
    have := (ι ⟨t, m⟩).2
    rwa [hι] at this
  have f : ∀ s : X.Au, s t = t → s ∈ X.PointwiseFixingSubgroup ℚ_[p]⟮t⟯ := fun s h => by rw [Fx_adjoin_eq]; exact mem_Fx_singleton_iff.2 h
  refine ⟨k, fd, M, hM, tM, le_antisymm (fun s hs => ?_) fun s hs => ?_⟩
  · exact (e ((galEquivFixingSubgroup _).symm ⟨s, f s (mem_pointwiseFixer_iff.1 hs t tM)⟩)).2 (mem_pointwiseFixer_iff.1 hs)
  · exact mem_pointwiseFixer_iff.2 ((e ((galEquivFixingSubgroup _).symm ⟨s, f s (h2 s hs)⟩)).1 hs)
end ProPGrothendieck.NodalFibres

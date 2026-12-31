import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodMaps.KummerRigidity
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Places.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedLine ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
theorem exists_inertia_moves_root_at_zero {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {x r : X.Ω} {V : X.ValuationRings} (h : Transcendental (Qb p) x) (v : IsPlaceTrivialOnConstants ℚ_[p] V) (l : V.valuation x < 1) (e : r ^ p ^ 1 = x) :
    ∃ g : X.Au, g x = x ∧ (∀ c, g (X.c c) = X.c c) ∧ g • V = V ∧ g r ≠ r := by
  have := isAlgebraic_adjoin_transcendental h
  have := charZero_ambientField (X := X)
  obtain ⟨s, i, o⟩ := (((kummerCharactersInertiaOnLine_of_padicPowers padicPowers_holds₄ rootsOfUnity_holds p _ X.Ω _ _ _ rfl (transcendental_adjoinSimple_gen h) ep_rootsOfUnity).2.2 0 isAlgebraic_zero).2 V (Pl_Qb_iff_Pl_padic.2 v) (by simpa using l)).2.1 1
  refine ⟨restrictScalarsAut₂ s, s.1.commutes (AdjoinSimple.gen _ x), geometric_fixes_const s, smul_valuationSubring_eq_iff₂.2 fun z => ((SurfaceActionLimitTower.GeometricIsomorphismCriterion.inertia_iff_decomposition v _).1 i z).symm, fun n => ?_⟩
  have := (o 1 r (by simpa using e)).symm.trans n
  rw [((rootsOfUnity_holds p X.Ω).2 _ ep_rootsOfUnity).1, mul_eq_right₀ fun z => (transcendental_sub_const_and_ne_zero h 0).2 (by rw [← e, z, zero_pow (NeZero.ne _)]), map_eq_one_iff _ X.c.injective] at this
  exact (X.ep 1).1.ne_one (by simpa using (Fact.out : p.Prime).one_lt) this
end ProPGrothendieck.HyperbolicCurves

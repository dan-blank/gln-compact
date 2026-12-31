import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.WeightOneClasses.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.PointHyperplane
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.MovingZeros

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Submodule
open scoped Pointwise Matrix
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] {A : Cu X Q} {n : ℕ} {l : Fin n → Q → ℂ_[p]} {g G : Fin n → X.Ω} {a : Fin n → Qb p}
theorem conjugate_of_eval_kernel_eq (nh : A.NonhyperellipticSeparation) (sp : ∀ f, A.Lw ⊤ f ↔ f ∈ span (Qb p) (Set.range g)) {V W : A.P} (h : pointHyperplane (fun i => X.ev V (g i)) = pointHyperplane fun i => X.ev W (g i)) : A.AreConjugatePlaces₂ ⊤ V W := nh V W fun H s o => by
  obtain ⟨a, rfl⟩ := (mem_span_range_iff_exists_fun _).1 ((sp _).1 s)
  have e : ∀ V : A.P, X.ev V (∑ i, a i • g i) = 0 ↔ (fun i => (a i : ℂ_[p])) ∈ pointHyperplane fun i => X.ev V (g i) := fun V => by
    rw [(eval_sum_smul_of_mem V.2.1 a fun i => ((sp _).2 (subset_span ⟨i, rfl⟩)).2.1 V).2, ← map_eq_zero (algebraMap (Qb p) ℂ_[p])]
    simp [pointHyperplane, PadicComplex.coe_eq]
  exact (e W).2 (h.le ((e V).1 o))
theorem good_form_of_zerosSimpleOrLeastOrder {m : ℕ} {V : Fin m → A.P} {H : X.Ω} (h : zerosSimpleOrLeastOrder ⊤ (span (Qb p) (Set.range g)) H V) (o : ∀ W : A.P, (fun i => X.ev W (g i)) ≠ 0) : A.Gd ⊤ H :=
  ⟨h.1.1, h.1.2.1, fun W z => (h.1.2.2 W z).resolve_right fun q => o W (funext fun i => ev_eq_of_valuation_sub_c_lt_one W.2.1 (by
    simpa using (q _ (subset_span ⟨i, rfl⟩)).trans_lt ((ev_eq_zero_iff_valuation_lt_one W.2.1 (h.1.1.2.1 W)).1 z)))⟩
variable (hp : p ≠ 2)
include hp
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
variable [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
end ProPGrothendieck.HyperbolicCurves

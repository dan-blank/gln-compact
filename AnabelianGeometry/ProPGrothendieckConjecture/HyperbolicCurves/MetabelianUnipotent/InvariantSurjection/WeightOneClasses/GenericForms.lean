import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.WeightOneClasses.MovingZeros

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Submodule
open scoped Pointwise
theorem eval_basis_ne_zero_of_basePointFree {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q} {n : ℕ} {g : Fin n → X.Ω} (sp : ∀ f, A.Lw ⊤ f ↔ f ∈ span (Qb p) (Set.range g))
    (h : ∀ V : A.P, ∃ G, A.Lw ⊤ G ∧ X.ev V G ≠ 0) (V : A.P) : (fun i => X.ev V (g i)) ≠ 0 := fun o => by
  obtain ⟨H, a, b⟩ := h V
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun _).1 ((sp _).1 a)
  exact b (by simp [(eval_sum_smul_of_mem V.2.1 c fun i => ((sp _).2 (subset_span ⟨i, rfl⟩)).2.1 V).2, fun i => show X.ev V (g i) = 0 from congrFun o i])
end ProPGrothendieck.HyperbolicCurves

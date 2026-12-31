import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part15
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.PlacesBaseChange
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CappedLevelSteps

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion Module
variable {p : ℕ} [Fact p.Prime]
omit [Fact p.Prime] in
theorem mem_closed_subgroup_of_free_generators_mem {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] {r} {x : Fin (r + 2) → P} (h : IsFreeProPOn₂ p x) (D : Subgroup P)
    (c : IsClosed (D : Set P)) (m : ∀ i, x i ∈ D) (g : P) : g ∈ D := by_contra fun hg => by
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (c.isOpen_compl.preimage (continuous_const_mul g)) (by simpa using hg)
  have hfin : Finite (P ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  obtain ⟨e, he⟩ := h.1 U.toOpenSubgroup
  have hD : IsPGroup p (P ⧸ U.toSubgroup) := IsPGroup.of_card (n := e) he
  let q := QuotientGroup.mk' U.toSubgroup
  have hq : IsLocallyConstant q := by
    have : DiscreteTopology (P ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
    exact (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  obtain ⟨t, ⟨h1, h2⟩, -⟩ := h.2 (D.map q) (hD.to_subgroup _) fun i => ⟨_, x i, m i, rfl⟩
  have := (h.2 _ hD (q ∘ x)).unique (y₁ := (D.map q).subtype.comp t) (y₂ := q) ⟨h1.comp Subtype.val, funext fun i => congrArg Subtype.val (congrFun h2 i)⟩ ⟨hq, rfl⟩
  obtain ⟨k, hk, hkg⟩ : q g ∈ D.map q := by nth_rw 2 [← this]; exact (t g).2
  exact hU (QuotientGroup.eq.1 hkg.symm : g⁻¹ * k ∈ U.toSubgroup) (by simpa using hk)
end ProPGrothendieck.CurveTowers.A

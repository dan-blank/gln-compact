import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicCurveGroup
import AnabelianGeometry.ProPGrothendieckConjecture.GenusZeroStatement
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.BasePoint
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FixedFieldCurve
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.CurveTower
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.CompleteCurveTower
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateTheorems

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck.L0 (Qb)
attribute [-instance] CurveHodgeTateWeights.FixedFieldTower.algebraConstantsKernelFixedField
theorem Fq_of_proP_of_markSys {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {g m : ℕ} {α β : Fin g → Q} {x : Fin (m + 1) → Q}
    (hp : p ≠ 2) (hP : ProP p Q) (h : CuspedSurfaceGroupWeights.MarkSys p α β x) : ProSigmaFreeGroups.IsFreeProSigmaOfRank p {p} Q (g + g + m) := by
  obtain ⟨a, ha⟩ : ∃ a, FreeSys p (⊤ : Subgroup Q) (g + g + m) a := ⟨_, CurveSurfaceGroup.as_free (show CurveSurfaceGroup.Pre p α β x from h.2.2)⟩
  refine ⟨hp, rfl, ⟨fun i => a i, by have := h.2.1; omega, fun G _ _ o v => ?_⟩, fun U q a b => ?_⟩
  · obtain ⟨t, ⟨t1, t2⟩, t3⟩ := ha G (.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun a b => o _ a b)) v
    refine ⟨t.comp ((MonoidHom.id Q).codRestrict ⊤ Subgroup.mem_top), ⟨t1.comp_continuous (continuous_id.subtype_mk _), funext t2⟩, fun s ⟨s1, s2⟩ => ?_⟩
    rw [← t3 (s.comp (Subgroup.subtype _)) ⟨s1.comp_continuous continuous_subtype_val, congrFun s2⟩]
    rfl
  · obtain ⟨e, he⟩ := hP _ U.isOpen inferInstance
    exact (Nat.prime_dvd_prime_iff_eq a Fact.out).1 (a.dvd_of_dvd_pow (he ▸ b))
end ProPGrothendieck.SurfaceGroupOuterActions.K

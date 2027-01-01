import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.CuspConjugators
namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.MayerVietoris₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.ProPTreeDecomposition Topology Filter
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem mv_sub {H0 : Subgroup (padicInertiaSubgroup p)} (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) {P : H0 → Prop}
    (h : ∀ᶠ σ : H0 in 𝓝 (1 : H0), P σ) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
      ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → P σ := by
  obtain ⟨U, hU, hUo, hU1⟩ := mem_nhds_iff.1 h
  have hO : IsOpen (Subtype.val '' U : Set (padicInertiaSubgroup p)) := hH0.isOpenMap_subtype_val U hUo
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO ⟨1, hU1, rfl⟩
  refine ⟨N.toSubgroup, N.isOpen', fun σ hσ => ?_, fun σ hσ => ?_⟩
  · obtain ⟨τ, -, rfl⟩ := hN hσ
    exact τ.2
  · obtain ⟨τ, hτ, he⟩ := hN hσ
    have : τ = σ := Subtype.ext he
    subst this
    exact hU hτ

end
end AbsoluteGrothendieck.SenWeightsSurfaceGroups.MayerVietoris₂

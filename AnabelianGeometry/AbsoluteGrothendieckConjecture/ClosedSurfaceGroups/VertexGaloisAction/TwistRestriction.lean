import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.CuspPreservingSection
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.CuspConjugators
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspWeights.EigenhomomorphismsKillCusps

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPTreeDecomposition
  AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_open_inertia_subgroup_subset_nhds {H0 : Subgroup (padicInertiaSubgroup p)} (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (U : Set H0)
    (hU : IsOpen U) (h1 : (1 : H0) ∈ U) : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      H ≤ H0 ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → σ ∈ U := by
  have hV : IsOpen (Subtype.val '' U) := hH0.isOpenEmbedding_subtypeVal.isOpenMap _ hU
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV ⟨1, h1, rfl⟩
  refine ⟨H.toSubgroup, H.isOpen', fun σ hσ => ?_, fun σ hσ => ?_⟩
  · obtain ⟨τ, -, rfl⟩ := hH hσ
    exact τ.2
  · obtain ⟨τ, hτ, h⟩ := hH hσ
    rwa [← Subtype.ext h]

theorem mulAut_mem_iff_of_inv_mul_mem₂ {F : Type} [Group F] {N V : Subgroup F} (hNV : N ≤ V) (T : MulAut F)
    (h : ∀ z, z⁻¹ * T z ∈ N) (u : F) : T u ∈ V ↔ u ∈ V := by
  have h1 := hNV (h u)
  constructor
  · intro h2
    have := V.mul_mem h2 (V.inv_mem h1)
    rwa [show T u * (u⁻¹ * T u)⁻¹ = u by group] at this
  · intro h2
    have := V.mul_mem h2 h1
    rwa [mul_inv_cancel_left] at this

theorem keeps_open {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p)))
    (hA : isJointlyContinuousAction p H0 F ρ) (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ actionPreservesSubgroup p ρ H V := by
  have : Finite (F ⧸ V) := V.quotient_finite_of_isOpen hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hNo : IsOpen (V.normalCore : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (V.normalCore_isClosed (V.isClosed_of_isOpen hV))
  obtain ⟨U, hUo, hU1, hU⟩ := grp_loc_triv p ρ hA V.normalCore hNo
  obtain ⟨H, hHo, hH, hHU⟩ := exists_open_inertia_subgroup_subset_nhds p hH0 U hUo hU1
  exact ⟨H, hHo, hH, fun σ hσ u => mulAut_mem_iff_of_inv_mul_mem₂ V.normalCore_le _ (hU σ (hHU σ hσ)) u⟩

end
end AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction

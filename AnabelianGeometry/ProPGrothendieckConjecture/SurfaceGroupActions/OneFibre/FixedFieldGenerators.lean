import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements
import AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Main

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M

theorem exists_finset_adjoin_eq_fixedField {k k' Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (ι : k →+* k') (T : BranchedGaloisCover k Q) (U : BranchedGaloisCover k' Q) (J : T.KK →+* U.KK) (h : T.Ext ι U J) (B : Finset U.KK)
    (hB : adjoin k' B = fx k' U.af ⊤) (hJ : ∀ z ∈ B, z ∈ J.range) :
    ∃ A : Finset T.KK, (∀ z ∈ A, J z ∈ B) ∧ adjoin k A = fx k T.af ⊤ := by
  obtain ⟨-, -, g3, g4, -⟩ := glu_holds₂ k k' Q ι T T U U J J h h
  have g5 := g4 ⊤ (by simp)
  refine ⟨B.preimage J J.injective.injOn, fun z hz => Finset.mem_preimage.1 hz, le_antisymm ?_ fun z hz => ?_⟩
  · rw [adjoin_le_iff]
    intro z hz
    have hz' : J z ∈ B := Finset.mem_preimage.1 hz
    refine (g3 _ z).1 ?_
    rw [← g5, ← hB]
    exact subset_adjoin _ _ hz'
  · have h1 := (g3 _ z).2 hz
    rw [← g5, ← hB] at h1
    refine (g3 _ z).1 (adjoin.mono _ _ _ ?_ h1)
    intro b hb
    obtain ⟨a, rfl⟩ := hJ b hb
    exact ⟨a, subset_adjoin _ _ (Finset.mem_preimage.2 hb), rfl⟩

end ProPGrothendieck.OpenSubgroupCriterionThirdCase

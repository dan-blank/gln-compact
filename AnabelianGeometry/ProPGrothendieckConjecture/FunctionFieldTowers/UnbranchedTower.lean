import AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.SurfaceGroupTower
import AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateTheorems

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (T : BranchedGaloisCover k Q)

theorem mem_lev (h : T.IsFreeOnPlacesWithGenus g) (hg : 2 ≤ g) (V : Subgroup Q) (hV : IsOpen (V : Set Q)) :
    IsFunctionFieldOfGenus k (fx k T.af V) (V.index * (g - 1) + 1) := by
  obtain ⟨⟨i1, i2, i3, rfl⟩, hF⟩ := h
  obtain ⟨M', _, j1, j2, _, j3, j', i, S', h1, -, h2, h3⟩ := ProfiniteSurfaceGroupLocal.riemannHurwitzOpenSubgroup_holds k (fx k T.af ⊤) Q T.KK T.af (fx k T.af ⊤).val V ⊥ ∅
    T.lin (fun z => (tower_mem_fixedField_top_iff T z).symm.trans ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, fun ⟨m, hm⟩ => hm ▸ m.2⟩) hV inferInstance bot_le
    (fun f hf => T.inj (hf.trans (map_one _).symm)) (fun O _ _ _ f hf => hF O f hf)
  obtain rfl : S' = ∅ := Finset.eq_empty_of_forall_notMem fun W hW => by simpa using (h2 W).1 hW
  refine genus_fixedField_of_range_eq T.lin V j' (fun z => ⟨fun h => (h1 z).1 fun d => h d.1 d.2, fun h d hd => (h1 z).2 h ⟨d, hd⟩⟩) ⟨j1, j2, j3, ?_⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (le_trans one_le_two hg)
  rw [hn] at h3 ⊢
  simp only [Finset.card_empty, Nat.add_sub_cancel] at h3 ⊢
  push_cast at h3
  zify
  linarith

omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]

end ProPGrothendieck

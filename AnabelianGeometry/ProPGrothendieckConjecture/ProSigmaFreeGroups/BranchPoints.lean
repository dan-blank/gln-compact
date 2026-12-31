import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.Statements

noncomputable section
namespace ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ IntermediateField ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck.L0 (Qb)

example : (∀ (p : ℕ) [Fact p.Prime] (k F : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (_ : k →+* Qb p) (r m c : ℕ) (T : BranchedGaloisCover k F)
    (B : Finset (Place k T.KK)), Fr p F r → IsFunctionFieldOfGenus k (fx k T.af ⊤) m → B.card = c + 1 → 2 * m + c ≤ r →
    (∀ g O, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af g O O → g = 1 ∨ ∃ f, ∃ O0 ∈ B, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af f O0 O) →
    ∃ (S : Finset (Place k (fx k T.af ⊤))) (n d : ℕ), S.card = d + 1 ∧ 2 * n + d = r ∧ IsFunctionFieldOfGenus k (fx k T.af ⊤) n ∧
      ∀ (W : Place k (fx k T.af ⊤)) (O : Place k T.KK), O.1.comap ((fx k T.af ⊤).val : _ →+* T.KK) = W.1 →
        (W ∉ S ↔ ∀ g, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af g O O → g = 1)) ↔ MaximalTowerBranchPoints := by
  have key : ∀ {F : Type} [One F] {a : Prop} {b : F → Prop}, (¬ a ↔ ∀ g, b g → g = 1) ↔ (a ↔ ∃ g, g ≠ 1 ∧ b g) := by
    intro F _ a b
    rw [← not_iff_not (a := a)]
    refine iff_congr Iff.rfl ⟨fun h ⟨g, x, y⟩ => x (h g y), fun h g y => by_contra fun x => h ⟨g, x, y⟩⟩
  constructor
  · rintro H p _ k _ _ _ F _ _ _ _ _ _ r T hF ⟨ι⟩ ⟨m, B, g, h, i, j⟩
    have := h.card_pos
    obtain ⟨S, n, d, a, b, c, e⟩ := H p k F ι r m (B.card - 1) T B hF g (by omega) (by omega) fun g O m =>
      or_iff_not_imp_left.2 fun o => let ⟨x, y, z, w⟩ := j O g o m; ⟨z, x, y, w⟩
    exact ⟨n, S, c, Finset.card_pos.1 (by omega), by omega, fun O W hW => key.1 (e W O (by ext z; exact (hW z).symm))⟩
  · intro H p _ k F _ _ _ _ _ _ _ _ _ ι r m c T B hF g h i j
    obtain ⟨n, S, a, b, d, e⟩ := H p k F r T hF ⟨ι⟩ ⟨m, B, g, Finset.card_pos.1 (by omega), by omega, fun O g o m =>
      let ⟨x, y, z, w⟩ := (j g O m).resolve_left o; ⟨y, z, x, w⟩⟩
    have := b.card_pos
    exact ⟨S, n, S.card - 1, by omega, by omega, a, fun W O hW => key.2 (e O W fun z => by rw [← hW]; rfl)⟩
end ProPGrothendieck.ProSigmaFreeGroups

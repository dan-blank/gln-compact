import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.Statements

noncomputable section
namespace ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField

example : (∀ (k X Y : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field X] [Field Y] [Algebra k X] [Algebra k Y]
    [Algebra X Y] [IsScalarTower k X Y] [Module.Finite X Y] (gX gY : ℕ), IsFunctionFieldOfGenus k X gX → IsFunctionFieldOfGenus k Y gY →
    ∀ (SX : Finset (Place k X)) (SY : Finset (Place k Y)),
    {O : Place k Y | ∃ W ∈ SX, ∀ x, x ∈ W.1 ↔ algebraMap X Y x ∈ O.1} ⊆ SY → ∀ m c : ℕ, 1 ≤ c →
    (c : ℤ) ≤ 2 * gX - 2 + SX.card → 2 * (gY : ℤ) - 2 + SY.card ≤ m * c → m ≤ Nat.card Gal(Y/X) →
    IsGalois X Y ∧ Nat.card Gal(Y/X) = m ∧ ∀ O : Place k Y, (¬ ∃ W ∈ SX, ∀ x, x ∈ W.1 ↔ algebraMap X Y x ∈ O.1) →
      ∀ s : Gal(Y/X), (∀ y, y ∈ O.1 ↔ s y ∈ O.1) → s = 1) ↔ GaloisOfSmallEulerCharacteristic := by
  constructor
  · intro h k _ _ _ M B _ _ _ _ _ _ _ g n m c S S' hM hB hc h0 h1 hS h2
    obtain ⟨a, b, d⟩ := h k M B g n hM hB S S' (fun O ⟨W, hW, e⟩ => hS O W hW (SetLike.ext fun x => (e x).symm)) m c hc
      (by omega) (by zify at h1; omega) h2
    exact ⟨b, a, fun O s hs => or_iff_not_imp_right.2 fun hn =>
      d O (fun ⟨W, hW, e⟩ => hn ⟨W, hW, SetLike.ext fun x => (e x).symm⟩) s hs⟩
  · intro h k M B _ _ _ _ _ _ _ _ _ _ g n hM hB S S' hS m c hc h0 h1 h2
    obtain ⟨a, b, d⟩ := h k M B g n m c S S' hM hB hc (by omega) (by zify; omega)
      (fun O W hW e => hS ⟨W, hW, fun x => by rw [← e]; rfl⟩) h2
    exact ⟨b, a, fun O hn s hs => (d O s hs).resolve_right fun ⟨W, hW, e⟩ => hn ⟨W, hW, fun x => by rw [← e]; rfl⟩⟩
end ProPGrothendieck.ProSigmaFreeGroups

import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements

noncomputable section
namespace ProPGrothendieck.IR
open Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (G : Set (Q → Q))
def HasCommutingPowersOnHomology (O : Subgroup Q) : Prop := ∀ k ∈ G, ∀ k' ∈ G, ∃ n ≠ 0, ∀ l : O →* Multiplicative ℤ_[p], Continuous l → ∀ y z z' : O, z = k^[n] (k'^[n] y) → z' = k'^[n] (k^[n] y) → l z = l z'
end
def T3 : Prop := ForallCompactLayerPair fun p _ Q _ _ G _ O _ _ _ _ => DetectsOrderPTranslations p (cs G) O → ∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → IsTraceRatioConstantAlong p (cs G) O (fun _ => True) l → l = 0
def R3 : Prop := ForallCompactLayerPair fun p _ _ _ _ G _ O _ _ _ _ => DetectsOrderPTranslations p (cs G) O → ¬ HasCommutingPowersOnHomology p (cs G) O → R2 p (cs G) O
def ProjectivePGroupCommutingPowers : Prop := ∀ (p r : ℕ) [Fact p.Prime], ∃ m ≠ 0, ∀ (C N : Type) [Field C] [CharZero C] [IsAlgClosed C] [Group N] (ρ : N →* Matrix (Fin r) (Fin r) C) (Z : Subgroup N) (e : ℕ), Z.Normal → Z.index = p ^ e →
  (∀ z ∈ Z, ∃ s, ρ z = scalar _ s) → ∀ u v, Commute (ρ u ^ m) (ρ v ^ m)
end ProPGrothendieck.IR

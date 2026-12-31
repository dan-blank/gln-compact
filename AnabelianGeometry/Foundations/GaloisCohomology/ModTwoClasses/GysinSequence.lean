import Mathlib
import AnabelianGeometry.Foundations.Valuations.ReesIzumi.Statement

noncomputable section

namespace PadicSections
namespace G
namespace ModTwoCohomologyClasses

open Classical Module Submodule
open CharactersAndValuations (Z2 ModTwoCharacters IsLocallyConstantTwoCocycle IsLocallyConstantCoboundary₂ cup)

def LocalDualityDegreeTwo (H : Type) [Group H] [TopologicalSpace H] : Prop :=
  (∀ κ κ' : H → H → Z2, IsLocallyConstantTwoCocycle H κ → IsLocallyConstantTwoCocycle H κ' → ¬ IsLocallyConstantCoboundary₂ H κ → ¬ IsLocallyConstantCoboundary₂ H κ' → IsLocallyConstantCoboundary₂ H (κ + κ')) ∧
  ∀ a ∈ ModTwoCharacters H, a ≠ 0 → (∃ b ∈ ModTwoCharacters H, ¬ IsLocallyConstantCoboundary₂ H (cup a b)) ∧
    ∀ (K : Subgroup H) (κ : H → H → Z2), (∀ g, g ∈ K ↔ a g = 0) → IsLocallyConstantTwoCocycle H κ →
      IsLocallyConstantCoboundary₂ K (fun g h : K => κ g.1 h.1)

def Lo : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [T2Space H] [TotallyDisconnectedSpace H],
  (∀ n : ℕ, (∀ K : Subgroup H, IsOpen (K : Set H) → finrank Z2 (ModTwoCharacters K) = 2 + n * K.index) → LocalDualityDegreeTwo H) ∧
  (Nat.card H = 1 ∨ Nat.card H = 2 → LocalDualityDegreeTwo H ∧ finrank Z2 (ModTwoCharacters H) + 1 = Nat.card H)

end ModTwoCohomologyClasses
end G
end PadicSections

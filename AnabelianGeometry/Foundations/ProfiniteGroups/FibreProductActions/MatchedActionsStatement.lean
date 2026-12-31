import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Abelianization

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace GenusZeroNumberField

open NrLE

def IsMarkedProLGroup (l : ℕ) [Fact l.Prime] (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    {I : Type} [DecidableEq I] (x : I → D) (ch : I → D →* Multiplicative ℤ_[l]) : Prop :=
  (∀ y : D, y ≠ 1 → ∃ V : OpenNormalSubgroup D, y ∉ (V : Subgroup D)) ∧
  (∀ V : OpenNormalSubgroup D, ∃ k : ℕ, Nat.card (D ⧸ (V : Subgroup D)) = l ^ k) ∧
  Gen x ∧ Ce x ∧ Sep D ∧ IsDualCharacterFamily₂ l x ch ∧
  (∀ j, 1 ≤ j → ∀ y ∈ ClosedLowerCentralTerm D j, ∀ N : ℕ, N ≠ 0 → y ^ N ∈ ClosedLowerCentralTerm D (j + 1) → y ∈ ClosedLowerCentralTerm D (j + 1)) ∧
  ∀ i (V : OpenNormalSubgroup D), ∃ k : ℕ, x i ^ (l ^ k) ∈ (V : Subgroup D)

end GenusZeroNumberField

end G
end PadicSections

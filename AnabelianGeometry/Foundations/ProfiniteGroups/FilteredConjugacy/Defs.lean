import Mathlib

namespace PadicSections
namespace G

structure PshFilt (A : Type) [Group A] [TopologicalSpace A] where
  K : ℕ → Subgroup A
  anti : ∀ i j, i ≤ j → K j ≤ K i
  closed : ∀ j, IsClosed (K j : Set A)
  sep : ∀ a : A, (∀ j, a ∈ K j) → a = 1

end G
end PadicSections

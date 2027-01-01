import Mathlib

noncomputable section

namespace PadicSections
namespace K
namespace ArchimedeanValuationEventually

def Arch (Γ : Type) [LinearOrderedCommGroupWithZero Γ] : Prop :=
  ∀ a b : Γ, a < 1 → b ≠ 0 → ∃ n : ℕ, a ^ n < b

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

end ArchimedeanValuationEventually
end K
end PadicSections

end

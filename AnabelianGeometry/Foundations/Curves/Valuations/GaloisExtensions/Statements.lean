import Mathlib

noncomputable section

namespace PadicSections
namespace K

def ValuationSubringsConjugate₂ : Prop :=
  ∀ (K K' : Type) [Field K] [Field K'] [Algebra K K'], IsGalois K K' →
    ∀ W₁ W₂ : ValuationSubring K',
      (∀ a : K, algebraMap K K' a ∈ W₁ ↔ algebraMap K K' a ∈ W₂) →
      ∃ σ : K' ≃ₐ[K] K', ∀ x : K', σ x ∈ W₂ ↔ x ∈ W₁

end K
end PadicSections

end

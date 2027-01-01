import Mathlib
import AnabelianGeometry.Foundations.Ordinarity.Frobenius.Model
import AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelPowers
import AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

universe u

namespace PadicSections
namespace O
open PadicSections.B

variable (q : ℕ)

def FiniteFieldModelExists : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    Nonempty (FrobeniusModel q k F)

end O
end PadicSections

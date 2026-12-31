import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable {U : Ultrafilter ℕ} {Nb Om : ℕ → Type} [∀ i, Field (Nb i)] [∀ i, Field (Om i)]
  [∀ i, Algebra (Nb i) (Om i)]

def BoundedDegreeGerms (M : ∀ i, IntermediateField (Nb i) (Om i)) (dg : ∀ i, Om i → ℕ) : Set (UP U Om) :=
  {x | ∃ w : ∀ i, Om i, (∀ᶠ i in (U : Filter ℕ), w i ∈ M i) ∧
    (∃ C : ℕ, ∀ᶠ i in (U : Filter ℕ), dg i (w i) ≤ C) ∧ x = mk U w}

end UltralimitFunctionField
end G
end PadicSections

import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable (U : Ultrafilter ℕ)

def U1 : Prop :=
  ∀ (k : ℕ → Type) [∀ i, Field (k i)], (∀ i, IsAlgClosed (k i)) → IsAlgClosed (UP U k)

def U8 : Prop :=
  (U : Filter ℕ) ≤ Filter.cofinite → ∀ (X : ℕ → Type) [∀ i, Nonempty (X i)] (Z : ∀ i, Set (X i)),
    (∀ N : ℕ, ∀ᶠ i in (U : Filter ℕ), (N : ℕ∞) ≤ (Z i).encard) →
    ∀ c : ℕ → ∀ i, X i, ∃ z : ∀ i, X i, (∀ᶠ i in (U : Filter ℕ), z i ∈ Z i) ∧
      ∀ n, ¬ ∀ᶠ i in (U : Filter ℕ), z i = c n i

end UltralimitFunctionField
end G
end PadicSections

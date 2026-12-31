import Mathlib
import AnabelianGeometry.Foundations.Curves.UltraproductPicard.Statement

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable (U : Ultrafilter ℕ) {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

def EventualGenusHypotheses (g : ℤ) : Prop :=
  (∀ i, IsAlgClosed (k i) ∧ B.IsFunField (k i) (L i)) ∧
    ∀ᶠ i in (U : Filter ℕ), B.IsGenus (k i) (L i) g

end UltralimitFunctionField
end G
end PadicSections

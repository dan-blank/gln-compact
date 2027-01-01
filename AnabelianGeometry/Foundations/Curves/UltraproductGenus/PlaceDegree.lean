import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs
import AnabelianGeometry.Foundations.Curves.UltraproductGenus.DivisorSums

noncomputable section
namespace PadicSections
namespace G
namespace UltralimitFunctionField
open PadicSections.B

def RiemannRochDegreeGeTwoGenusSubOne : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra K F], IsAlgClosed K → B.IsFunField K F → ∀ g : ℤ, B.IsGenus K F g → ∀ D : B.HDiv K F, 2 * g - 1 ≤ D.deg → (Module.finrank K (B.LSp D) : ℤ) = D.deg + 1 - g
variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

end UltralimitFunctionField
end G
end PadicSections

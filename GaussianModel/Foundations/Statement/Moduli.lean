import GaussianModel.Foundations.Statement.TangentLines
import GaussianModel.Foundations.Statement.FieldOfIntegers
import GaussianModel.Foundations.Statement.LinesOfPrimes

namespace GaussianFoundations.Moduli
open Filter Galois Lines Places Integers
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L']

def Extends {L₀ : Lin} [World L₀] {k F : SubField L₀} (τ : PartialFieldEmb F L) (e : PartialFieldEmb k L) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L₀.Sub ι⦄, k X → τ X = e X

end GaussianFoundations.Moduli

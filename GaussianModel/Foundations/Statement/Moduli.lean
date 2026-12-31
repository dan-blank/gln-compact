import GaussianModel.Foundations.Statement.TangentLines
import GaussianModel.Foundations.Statement.FieldOfIntegers
import GaussianModel.Foundations.Statement.LinesOfPrimes

namespace GaussianFoundations.Moduli
open Filter Galois Lines Places Integers
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L']

def Extends {L₀ : Lin} [World L₀] {k F : SubField L₀} (τ : PartialFieldEmb F L) (e : PartialFieldEmb k L) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L₀.Sub ι⦄, k X → τ X = e X

def Commutes (c : SmoothCurve L) (c' : SmoothCurve L') {M : SubField L} (τ : PartialFieldEmb M L') : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ (ξ), M X → τ (c.flow ξ X) = c'.flow ξ (τ X)

end GaussianFoundations.Moduli

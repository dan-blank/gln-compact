import GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.FieldOfCodes

noncomputable section
namespace Maass.Legs.ReciprocityClassField.ClassField
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter Topology MeasureTheory
open GaussianFoundations.Ideles (Place pnorm primeClass Onto toFlow)
open Square (selecting)

variable {F : Type} [Field F] [NumberField F] {L L' : Lin} [World L] {D : PrimeDivisors L Nat.Primes} {Y Y' : Flow} {ι : Type} [Finite ι]
  {q : Onto F Y} {div : Place F → L.Div} {A : Y → L.Sub ι}

variable [Sheaves L] [Places L] {θ : Classes D Y}

variable (θ) in
def Moves : Prop := ∀ g : Y, g ≠ 1 → ∃ A : Y → L.Sub Unit, θ.IsCode A ∧ A g ≠ A 1

end Maass.Legs.ReciprocityClassField.ClassField

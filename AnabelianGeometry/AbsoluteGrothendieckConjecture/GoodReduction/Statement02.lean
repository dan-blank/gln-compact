import AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.PicardStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.CharacteristicZero.SpecialisedField

namespace AbsoluteGrothendieck.ReductionOfPlaces
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial Filter
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord IsRiemannGenus gen)
open AbsoluteGrothendieck.ClassGroupPTorsion (Fb Ind pcO subringSpecialization pcF pcGood pcK)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CurvePicardCorrespondences (Cv RankOneReductionValuation)
open scoped IntermediateField
noncomputable section

def Low (l : ℕ) (k : Type) [Field k] (M : Type) [Field M] [Algebra (RatFunc k) M] [Algebra k M] : Prop :=
  ∃ f : Fin (2 * gen k M) → M, Ind l f ∧ ∀ (i : Fin (2 * gen k M)) (V : Place k M), (l : ℤ) ∣ ord V (f i)
def DivisibleOrderFunctionsLeContinuum : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (X : Cv k),
  Cardinal.mk k ≤ Cardinal.continuum → Low l k X.F

end
end AbsoluteGrothendieck.ReductionOfPlaces

import AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.IntermediateStatements
set_option autoImplicit false
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.KummerSplitting
open NumberField Polynomial

variable {F : Type} [Field F] [NumberField F]

instance sp_nf (p : F[X]) : NumberField (SplittingField p) :=
  haveI : CharZero (SplittingField p) :=
    charZero_of_injective_algebraMap (algebraMap F _).injective
  haveI : FiniteDimensional ℚ (SplittingField p) := Module.Finite.trans F _
  { }

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.KummerSplitting

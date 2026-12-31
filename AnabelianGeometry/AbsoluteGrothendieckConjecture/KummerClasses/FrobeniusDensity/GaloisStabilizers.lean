import AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.IntermediateStatements
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃
open NumberField IsDedekindDomain
open scoped Pointwise

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
  [IsGalois L L']

instance fr_galG : IsGaloisGroup (L' ≃ₐ[L] L') (𝓞 L) (𝓞 L') :=
  IsGaloisGroup.of_isFractionRing (L' ≃ₐ[L] L') (𝓞 L) (𝓞 L') L L'

instance fr_galH (H : Subgroup (L' ≃ₐ[L] L')) :
    IsGaloisGroup H (𝓞 (FixedPoints.intermediateField H : IntermediateField L L')) (𝓞 L') :=
  IsGaloisGroup.of_isFractionRing H _ (𝓞 L')
    (FixedPoints.intermediateField H : IntermediateField L L') L'

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃

import AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.IntermediateStatements
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃
open NumberField IsDedekindDomain

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

section
variable (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']

instance fr_ram_sep : Algebra.IsSeparable (FractionRing (𝓞 L)) (FractionRing (𝓞 L')) := by
  infer_instance

end

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃

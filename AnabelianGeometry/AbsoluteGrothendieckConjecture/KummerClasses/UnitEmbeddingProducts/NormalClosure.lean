import AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.IntermediateStatements

namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.UnitEmbeddingProducts
open NumberField

variable (k : Type) [Field k] [NumberField k]

noncomputable abbrev complexNormalClosure : IntermediateField ℚ ℂ := IntermediateField.normalClosure ℚ k ℂ

instance instNumberFieldComplexNormalClosure : NumberField (complexNormalClosure k) := {}

variable {k}

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.UnitEmbeddingProducts

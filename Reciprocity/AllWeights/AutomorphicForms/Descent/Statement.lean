import Reciprocity.FontaineMazur.Automorphy.NumberFields.Statement

namespace ReciprocityAllWeights

def InductionOverEveryField : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], RamanujanSelberg.C1 F K

def EveryField : Prop :=
  AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F], FontaineMazurTheory.GeometricRepresentationsHaveTheirFormsOver F

end ReciprocityAllWeights

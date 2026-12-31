import Mathlib
import AnabelianGeometry.AbsoluteGrothendieckConjecture.BirationalSections.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.IntermediateStatements
namespace AbsoluteGrothendieck.LocalPointsOfSections
open AbsoluteGrothendieck.BirationalSectionLocalPoints Pointwise
noncomputable section
variable (k : Type) [Field k] [NumberField k]

abbrev RatFuncAlgebraicClosure : Type := AlgebraicClosure (RatFunc k)
abbrev ConstantFieldClosure : Type := Kb k (RatFunc k)
abbrev GG : Type := ConstantFieldClosure k ≃ₐ[k] ConstantFieldClosure k
abbrev PP : Type := RatFuncAlgebraicClosure k ≃ₐ[RatFunc k] RatFuncAlgebraicClosure k
variable {k}
end
end AbsoluteGrothendieck.LocalPointsOfSections

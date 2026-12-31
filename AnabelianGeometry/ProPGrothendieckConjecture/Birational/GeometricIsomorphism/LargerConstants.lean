import AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.GaloisExtension
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lifting
import AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.AbsoluteForm.CharacterNormalisedAtPlace

noncomputable section
namespace ProPGrothendieck.Birational₂
open Subgroup IntermediateField
section
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {K F : IntermediateField L Ω} (h : K ≤ F)
variable [a : Algebra.IsAlgebraic F Ω]
instance isAlgebraic_extendScalars : Algebra.IsAlgebraic (extendScalars h) Ω := a
end
end ProPGrothendieck.Birational₂

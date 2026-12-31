import AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.CharacterSeparation

open NumberField Filter RamanujanSelberg Topology
open GaussianFoundations.Motives (Qbar GalQ)
open GaussianFoundations.Ideles (primeClass atFin)
open Automorphic (IsChar)
open Automorphic.Curve (extend)

noncomputable section
namespace GeneralLinearForms.WeilForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted
open IntermediateField

namespace WeilFormInfinitePlaces
variable {M : Model} {P : RealPlace M} (n : P.Natural) {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]

instance instNumberFieldSubtypeQbarMemIntermediateFieldRatAdjoinCoeFinset (s : Finset Qbar) : NumberField (adjoin ℚ (s : Set Qbar)) := { to_finiteDimensional := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x }
include n
end WeilFormInfinitePlaces

end GeneralLinearForms.WeilForms

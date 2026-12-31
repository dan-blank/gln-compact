import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Existence

noncomputable section

namespace PadicSections
namespace G
namespace PrimeIndexKummerExtension

open GenusZeroSpecialisation HR SpecialisationGaussData Polynomial

variable {K : Type} [Field K]

def lin (x : Option (HE.Cl K)) : RatFunc (HE.Cl K) :=
  match x with
  | some c => RatFunc.X - algebraMap (HE.Cl K) (RatFunc (HE.Cl K)) c
  | none => 1

end PrimeIndexKummerExtension

open PrimeIndexKummerExtension GenusZeroSpecialisation HR SpecialisationGaussData Polynomial

end G
end PadicSections

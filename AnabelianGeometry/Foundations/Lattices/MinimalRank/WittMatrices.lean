import Mathlib
import AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Defs
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Algebraicity
import AnabelianGeometry.Foundations.Valuations.NewtonBounds.Defs
import AnabelianGeometry.Foundations.Families.IdempotentTower.BasisInduction
import AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.RepeatedWords
import AnabelianGeometry.Foundations.LocalFields.WittRing.Statement
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.StablePart

noncomputable section

namespace PadicSections
namespace G
namespace PeriodicCornerMatrix

open KummerReductionSourceData HE DigitBackgroundSet TruncatedWittModel

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}

def phi (X : Src K) (om : TeichmullerMapData X.k p) : WittRingOfSource X om →+* PadicAlgCl p := (TeichmullerWittSubring X.k om (qq X)).subtype

end PeriodicCornerMatrix
end G
end PadicSections

import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.PicardTorsion
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.PlaceReductionStatements

noncomputable section

open Polynomial

namespace PadicSections
namespace H

open PadicSections.B

def OrderDivisibleEverywhere {K F : Type} [Field K] [Field F] [Algebra K F] (n : ℕ) (f : F) : Prop :=
  ∀ V : HPlace K F, ∃ h : F, V.1.valuation (f / h ^ n) = 1

end H
end PadicSections

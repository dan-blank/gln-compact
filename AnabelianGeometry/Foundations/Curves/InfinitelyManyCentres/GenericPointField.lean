import Mathlib
import AnabelianGeometry.Foundations.Curves.DiagonalDescent.CoordinateUniformizer
import AnabelianGeometry.Foundations.Curves.CartierOperator.ExponentUniqueness
import AnabelianGeometry.Foundations.Curves.GeneralPoints.AvoidanceLemmas
import AnabelianGeometry.Foundations.Curves.DerivationProperties.Main
import AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.InverseValue
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part11
import AnabelianGeometry.Foundations.Curves.DiagonalCentre.KummerFunctionNumerator
import AnabelianGeometry.Foundations.AbelianVarieties.GeneratingCurves.Lemmas

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem mapDomain_point_sub_point {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (rp : C.CurvePlace₂ → C.CurvePlace₂)
    (V W : C.CurvePlace₂) : Finsupp.mapDomain rp (C.pnt V - C.pnt W) = C.pnt (rp V) - C.pnt (rp W) := by
  rw [Finsupp.mapDomain_sub, Cv.pnt, Cv.pnt, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  rfl

end PadicSections.G

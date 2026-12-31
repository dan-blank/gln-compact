import Mathlib
import AnabelianGeometry.Foundations.Curves.DiagonalCentre.CharacterSum
import AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.TorsionLifts
import AnabelianGeometry.Foundations.Curves.DiagonalCentre.LeadingTerms
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.Supports
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaIndependence.ThetaShift
import AnabelianGeometry.Foundations.AbelianVarieties.EigenSectionExistence.TranslationPreservesSections

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def KummerFunctionNumerator (T : ThetaVarietyData K Ω) (m : ℕ) (a b : T.M) : T.M → Ω :=
  fun Z => T.ϑ (m • Z + b + a) / T.χx (m • a) Z

def KummerFunctionDenominator (T : ThetaVarietyData K Ω) (m : ℕ) (b : T.M) : T.M → Ω := fun Z => T.ϑ (m • Z + b)

end PadicSections.G

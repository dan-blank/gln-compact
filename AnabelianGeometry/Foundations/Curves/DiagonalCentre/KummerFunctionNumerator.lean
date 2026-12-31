import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.TorsionLifts
import AnabelianGeometry.Foundations.Valuations.PlaceExtension.CompositeSpecialization
import AnabelianGeometry.Foundations.Curves.AutomorphismAction.Main02
import AnabelianGeometry.Foundations.AbelianVarieties.Homomorphisms.ConstantImageZero
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaDescent.TorsionPointField
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part12
import AnabelianGeometry.Foundations.Curves.PlaceSpecialization.Extension
import AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.Supports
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

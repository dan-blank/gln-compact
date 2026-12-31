import Mathlib
import AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusOnClasses.Uniqueness
import AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusOnClasses.ReductionAgreement
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem tilt_class_frobenius_holds (hN : N1) (hW2 : W2) : TiltClassFrobenius := tilt_class_frobenius_of hN (cover_frobenius_unique_holds hN hW2) tilt_agrees_reduction_holds

end PadicSections.G.LocalCurveModels

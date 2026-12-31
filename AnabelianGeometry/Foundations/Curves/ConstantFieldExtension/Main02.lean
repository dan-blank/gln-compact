import Mathlib
import AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.DegreeOnePlace
import AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.OrdinaryInvariance
import AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Descent
import AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Continuity
import AnabelianGeometry.Foundations.FundamentalGroups.FiniteFibres.PowerEigenvalueRatio
import AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.FrobeniusExistence
import AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.ConstantsInValuationRing
import AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.InfinitelyManyPlaces
import AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.ExtensionToClosure

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open OrdinaryFrobeniusCriterion OrdinaryConstantExtensionIff

theorem comap_below_comap_eq_below {K : Type} [Field K] {M : IntermediateField K (HE.Cl K)}
    (φ : HE.Cl M ≃+* HE.Cl K)
    (hφ : ∀ x : M, φ (algebraMap M (HE.Cl M) x) = ((RingEquiv.refl M) x : HE.Cl K))
    (w : ValuationSubring (HE.Cl K)) :
    (HE.below (w.comap φ.toRingHom)).comap (algebraMap K M) = HE.below w := by
  ext x
  simp only [HE.below, ValuationSubring.mem_comap]
  show φ (algebraMap M (HE.Cl M) (algebraMap K M x)) ∈ w ↔ _
  rw [hφ]
  exact Iff.rfl

end FunctionFieldLFunctionRoots
end G
end PadicSections

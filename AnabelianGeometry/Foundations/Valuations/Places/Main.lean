import AnabelianGeometry.Foundations.Valuations.Places.FiniteOrbits

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots CharacterSumRootsModLevel EulerProductAndPowerSums KummerReductionSourceData

theorem act_inv_act₂ {K : Type} [Field K] (τ : HE.GK K) (u : ValuationSubring (HE.Cl K)) :
    HE.act τ⁻¹ (HE.act τ u) = u := by
  ext a
  show τ.symm ((τ⁻¹).symm a) ∈ u ↔ a ∈ u
  rw [AlgEquiv.aut_inv, AlgEquiv.symm_symm, AlgEquiv.symm_apply_apply]

end AffineCurveCorrespondences
end G
end PadicSections

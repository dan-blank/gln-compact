import Mathlib
import AnabelianGeometry.Foundations.Curves.AffineCurves.Defs

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ)

def InertIffFixesPlaceAndConstants : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (g : HE.GK K) (w : ValuationSubring (HE.Cl K)), w ≠ ⊤ →
  (HE.InertAt g w ↔ HE.act g w = w ∧ ∀ c ∈ HE.kSet (K := K) p, g c = c)

def PlacesOverPlaceConjugate : Prop := ForallGlobalFunctionField fun _ _ _ _ K _ _ => ∀ (F : IntermediateField K (HE.Cl K)) (w₁ w₂ : ValuationSubring (HE.Cl K)), FiniteDimensional K F →
  w₁.comap (algebraMap F (HE.Cl K)) = w₂.comap (algebraMap F (HE.Cl K)) → ∃ h ∈ F.fixingSubgroup, HE.act h w₁ = w₂

end AffineCurveCorrespondences
end G
end PadicSections

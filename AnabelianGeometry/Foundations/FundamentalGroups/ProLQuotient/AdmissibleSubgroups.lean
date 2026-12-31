import AnabelianGeometry.Foundations.Curves.AffineCurves.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants
import AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.InertiaFixesConstants

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ)

def IsAdmissibleSubgroup (X : Cv K) (U : Subgroup (HE.GK K)) : Prop :=
  IsOpen (U : Set (HE.GK K)) ∧ U ≤ X.G ∧ (∀ h ∈ X.G, ∀ u ∈ U, h * u * h⁻¹ ∈ U) ∧
  (∀ w, Gd X.F X.S w → ∀ i ∈ X.G, HE.InertAt i w → i ∈ U) ∧
  (∀ h ∈ HE.barPart (K := K) p X.G, ∃ e : ℕ, h ^ l ^ e ∈ U)

theorem mem_geometricProLKernelSet_iff {X : Cv K} {g : HE.GK K} :
    g ∈ GeometricProLKernelSet p l X ↔ ∀ U, IsAdmissibleSubgroup p l X U → g ∈ U := by
  constructor
  · rintro h U ⟨h1, h2, h3, h4, h5⟩
    exact h U h1 h2 h3 h4 h5
  · intro h U h1 h2 h3 h4 h5
    exact h U ⟨h1, h2, h3, h4, h5⟩

end AffineCurveCorrespondences
end G
end PadicSections

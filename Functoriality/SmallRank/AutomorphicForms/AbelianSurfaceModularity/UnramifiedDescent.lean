import Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.GroupObjectPullback
import Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.SerreFlat
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (Sph UnramifiedWithFrobeniusCharpoly)
open AutomorphicTensorProduct (Isob cf)
open EllipticTateModule (SplC)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.AbelianSurfaceAuxiliary

namespace SphericalDescentParameters
theorem inj {l : ℕ} [Fact l.Prime] : Function.Injective (algebraMap (Ol l) (Ql l)) :=
  FaithfulSMul.algebraMap_injective _ _
theorem charpoly_eq_of_iso₂ {A : Type} [CommRing A] {H : Subgroup G} {r r' : Rep 2 A} (h : Iso H r r') {g : G} (hg : g ∈ H) :
    (r' g).val.charpoly = (r g).val.charpoly := by
  obtain ⟨Y, hY⟩ := h
  have e₂ : (r' g).val = Y.val * (r g).val * (Y⁻¹).val := congrArg Units.val (hY g hg)
  have e₃ : (Y⁻¹).val * (Y.val * (r g).val) = (r g).val := by rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [e₂, Matrix.charpoly_mul_comm, e₃]
theorem one_of_iso {A : Type} [CommRing A] {H : Subgroup G} {r r' : Rep 2 A} (h : Iso H r r') {g : G} (hg : g ∈ H)
    (e : r' g = 1) : r g = 1 := by
  obtain ⟨Y, hY⟩ := h
  have e₁ := hY g hg
  rw [e] at e₁
  have : r g = Y⁻¹ * (Y * r g * Y⁻¹) * Y := by group
  rw [this, ← e₁]; group
end SphericalDescentParameters

end TotallyRealModularity.AbelianSurfaceAuxiliary

import ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.EquivariantMapDerivatives
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.CapelliGelfandInvariants
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

def SphericalEigenvalueInverseRoots₂ : Prop := ∀ (k : Type) [Field k] [NumberField k] (N : ℕ) (v : RamanujanSelberg.Pl k) (x : Dat k) (t : Fin N → ℂ)
  (g : GL (Fin N) (v.adicCompletion k)), (∀ i, t i ≠ 0) → (∀ m, x v m = ∑ i, (t i)⁻¹ ^ m) → evX x v g⁻¹ = sphericalHeckeEigenvalue₂ v t g

def SphericalEigenvalueInverseRootsClaim : Prop := SphericalEigenvalueInverseRoots₂
end ArtinGalois.AutomorphicHeckeAnalysis.CapelliGelfandInvariants

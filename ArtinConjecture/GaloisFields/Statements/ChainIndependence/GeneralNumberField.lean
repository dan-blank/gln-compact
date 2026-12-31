import ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.CapLabels
import ArtinConjecture.GaloisFields.Statements.ChainIndependence.Independence
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.HomologousChainsHadamardShortVectors
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble
def HadamardShortLatticeVectorsAtPoint : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (z : X.Z) (d : ℕ) (v : Fin d → Fin N → K), X.Std → z.1 ∈ X.cone → (∀ i, Setup.InLat z.2.out (v i)) →
  (∀ i, X.scaleFreeLength z (v i) < 1) → ∃ x : Fin N → K, x ≠ 0 ∧ ∀ i, x ⬝ᵥ v i = 0
end ArtinGalois.HomologousChainsHadamardShortVectors

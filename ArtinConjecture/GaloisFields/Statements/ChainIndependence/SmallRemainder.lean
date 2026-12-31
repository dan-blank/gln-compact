import ArtinConjecture.GaloisFields.Statements.ChainIndependence.GeneralNumberField
import ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.CapLabels
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.FactorFourRemainder
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
def Small4 (X : Setup K N) {d : ℕ} (σ : Fin d → X.Z) : Prop :=
  ∀ i j (v : Fin N → K), X.scaleFreeLength (σ i) v ≤ 4 * X.scaleFreeLength (σ j) v
end ArtinGalois.FactorFourRemainder

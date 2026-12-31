import ArtinConjecture.GaloisFields.Statements.CohomologyModel.TensorDescription
import Reciprocity.RegularWeight.RealGroups.ComplexPlace.MatrixCoefficients
set_option autoImplicit false
open scoped Matrix Kronecker Matrix.Norms.Operator
open AutomorphicRepresentationsGL LocalHarmonicAnalysis UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
noncomputable section
namespace ArtinGalois.CochainHighestWeightDetection
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
open AutomorphicCohomology.ComplexPlaceStatements
def k0 {N : ℕ} (a b : Fin N → ℤ) (j : Fin N) : ℤ := b j.rev - a j - ((N : ℤ) - 1 - 2 * j)
def FrobeniusReciprocityCochains : Prop := ∀ (N : ℕ) (δ : Type) [Fintype δ] [DecidableEq δ] (c : (complexGLSymmetricSpace N).CoefficientSystem δ) (Y : SymplecticTransfer.URep (GL (Fin N) ℂ))
  (u₀ : Y.E) (k : Fin N → ℤ), u₀ ≠ 0 →
  Maps (MonoidHom.id _) (Submodule.span ℂ (principalSeriesKFinite fun i => chC (k i) 0)) (LocalHarmonicAnalysis.Lr.MatrixCoefficientModule Y u₀) →
  (∀ p q, ∃ F, SmoothG F ∧ ∀ κ ∈ UnitaryMaximalCompact ℂ (Fin N), F κ = c.W κ p q) →
  ∃ ev : Y.E →ₗ[ℂ] ℂ, ∀ x ∈ c.RelativeLieCochains (ur Y), HasTorusWeight c k (fun p => ev (x p)) ∧ ((fun p => ev (x p)) = 0 → x = 0)
end ArtinGalois.CochainHighestWeightDetection

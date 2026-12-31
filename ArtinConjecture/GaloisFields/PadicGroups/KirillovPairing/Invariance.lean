import ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SphericalLineInert
import ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitFunctionalHypotheses
import ArtinConjecture.GaloisFields.PadicGroups.KirillovPairing.Hermitian
import ArtinConjecture.GaloisFields.PadicGroups.WhittakerModels.Uniqueness
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.KirillovFormInvariance

theorem hermitian_kirD_swap_eq_conj {x : LocalCorrespondence.LF} {m : ℕ} (D : LocalCorrespondence.Ms x) (X Y : x.G (m + 1) → ℂ) :
    ArtinGalois.EllipticWhittakerLocal.kirD D Y X = conj (ArtinGalois.EllipticWhittakerLocal.kirD D X Y) := by
  unfold ArtinGalois.EllipticWhittakerLocal.kirD
  rw [← iwasawaIntegral_conj]
  congr 1; funext h
  simp [mul_comm]

end ArtinGaloisProofs.KirillovFormInvariance

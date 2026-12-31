import ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SphericalLineInert
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.KirillovFormInvariance

theorem ev_conj {x : LocalCorrespondence.LF} {n : ℕ} (f : x.G n → ℂ) (M : Matrix (Fin n) (Fin n) x.K) :
    LocalCorrespondence.ev (fun g => conj (f g)) M = conj (LocalCorrespondence.ev f M) := by
  unfold LocalCorrespondence.ev; split_ifs <;> simp

theorem iwasawaIntegral_conj {x : LocalCorrespondence.LF} {m : ℕ} (D : LocalCorrespondence.Ms x) (f : x.G m → ℂ) :
    LocalCorrespondence.iwasawaIntegral₂ D (fun g => conj (f g)) = conj (LocalCorrespondence.iwasawaIntegral₂ D f) := by
  unfold LocalCorrespondence.iwasawaIntegral₂
  rw [starRingEnd_apply, tsum_star]
  congr 1; funext a
  rw [← starRingEnd_apply]
  simp only [ev_conj, integral_conj, map_mul, map_prod, map_zpow₀, Complex.conj_natCast]

end ArtinGaloisProofs.KirillovFormInvariance

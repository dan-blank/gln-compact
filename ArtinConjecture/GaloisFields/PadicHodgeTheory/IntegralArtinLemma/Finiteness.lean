import ArtinConjecture.GaloisFields.PadicHodgeTheory.IntegralArtinLemma.CosetRepresentatives
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.fin178
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem piT_dvd_varpi_sq (z : Fl p) : piT z ∣ varpi z ^ 2 := by
  have hz1 : z = zr z 1 ^ p := by
    unfold zr
    conv_lhs => rw [← (iterateFrobeniusEquiv (Fl p) p 1).apply_symm_apply z]
    rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def, pow_one]
  have h1 : piT z = (zr z 1 - 1) ^ p := by
    unfold piT
    rw [sub_pow_char, one_pow, ← hz1]
  rw [h1, ArtinGaloisProofs.CyclotomicDescentTrace.varpi_eq, ← pow_mul]
  exact pow_dvd_pow _ (by have := hp.out.two_le; omega)

theorem varpi_mem {z : Fl p} (hz : IsZeta z) : varpi z ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p) :=
  fun g hg => ArtinGaloisProofs.CyclotomicDescentTrace.varpi_fix hz g (ArtinGaloisProofs.CyclotomicDescentTrace.chi_of_mem hg)

theorem kerEps_normal : (kerEps (p := p)).Normal := by unfold kerEps; infer_instance

end
end ArtinGaloisProofs.fin178

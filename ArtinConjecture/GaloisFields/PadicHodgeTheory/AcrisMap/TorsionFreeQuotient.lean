import ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.IwasawaTwist
import ArtinConjecture.GaloisFields.PadicHodgeTheory.ModPIsomorphism.TorsionFree
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus ArtinGaloisProofs.annulusQuotModPIsoCircle_holds
namespace ArtinGaloisProofs.beta178
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem pflat_ne : tiltOfP p ≠ 0 := fun h => by
  obtain ⟨x, hx⟩ := (PadicHodge.fl1 (p := p)).surj 0
  have h1 := (PadicHodge.fl1 (p := p)).pb
  have h2 : (tiltOfP p * x).untilt = (tiltOfP p).untilt * x.untilt := map_mul _ _ _
  change (tiltOfP p).untilt = _ at h1
  rw [h1, hx, mul_zero, h, zero_mul] at h2
  rw [h] at h1
  rw [h2] at h1
  have h3 := congrArg (fun y : PadicComplexIntegers₃ p => (y : ℂ_[p])) h1
  simp at h3
  exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast h3.symm)

instance commRing_polynomial_Q : CommRing (Polynomial (Q p)) := Polynomial.commRing

end
end ArtinGaloisProofs.beta178

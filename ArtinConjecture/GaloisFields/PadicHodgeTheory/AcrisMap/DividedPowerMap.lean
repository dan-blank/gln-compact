import ArtinConjecture.GaloisFields.PadicHodgeTheory.AcrisMap.AdicCompletion
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus ArtinGaloisProofs.annulusQuotModPIsoCircle_holds
namespace ArtinGaloisProofs.beta178
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem φA_tm' (x : Fl p) : φA (tm x) = tm (x ^ p) := by
  simp [φA, WittVector.map_teichmuller, frobenius_def]

def itA : ℕ → (Ainf p →+* Ainf p)
  | 0 => RingHom.id _
  | k + 1 => (φA (p := p)).toRingHom.comp (itA k)

theorem iterFrobeniusAinf_succ (k : ℕ) (a : Ainf p) : itA (k + 1) a = φA (itA k a) := rfl

theorem iterFrobeniusAinf_apply (k : ℕ) (a : Ainf p) : itA k a = (⇑(φA (p := p)))^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterFrobeniusAinf_succ, ih, Function.iterate_succ_apply']

theorem iterFrobeniusAinf_u (k : ℕ) : itA k (u p) = u p ^ p ^ k := by
  induction k with
  | zero => simp [itA]
  | succ k ih =>
    rw [iterFrobeniusAinf_succ, ih, map_pow, u, φA_tm']
    change (WittVector.teichmuller p (tiltOfP p ^ p)) ^ p ^ k = (WittVector.teichmuller p (tiltOfP p)) ^ p ^ (k + 1)
    rw [map_pow, ← pow_mul, pow_succ']

theorem iterFrobeniusAinf_galois (k : ℕ) (g : Γ p) (a : Ainf p) : itA k (σA g a) = σA g (itA k a) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterFrobeniusAinf_succ, iterFrobeniusAinf_succ, ih, σA_φA]

end
end ArtinGaloisProofs.beta178

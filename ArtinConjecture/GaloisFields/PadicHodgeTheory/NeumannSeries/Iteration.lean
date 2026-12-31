import ArtinConjecture.GaloisFields.PadicHodgeTheory.NeumannSeries.SingleStep
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.gap178k
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem divW_neg {z : Fl p} {k : ℕ} {f : ℤ → Fl p} (hf : VarpiPowDvdCoeff z k f) : VarpiPowDvdCoeff z k (-f) :=
  fun n => by simpa using (hf n).neg_right

theorem pert_bound {z : Fl p} {n : ℕ} (B : Matrix (Fin n) (Fin n) (Fl p)) {P : ℕ}
    (hB : ∀ i j, piT z ^ P ∣ B i j - if i = j then 1 else 0) (h3 : 3 * (p - 1) ≤ P) (t : ℕ)
    {a : Fin n → ℤ → Fl p} (ha : ∀ i, VarpiPowDvdCoeff z t (a i)) (j : Fin n) :
    VarpiPowDvdCoeff z (t + P + 3) ((∑ i, B i j • a i) - a j) := by
  have e : (∑ i, B i j • a i) - a j = ∑ i, (B i j - if i = j then 1 else 0) • a i := by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  rw [e]
  refine divW_sum _ _ fun i _ => fun k => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  have h1 := varpi_pow_dvd_of_piT_pow_dvd h3 (hB i j)
  rw [show t + P + 3 = (P + 3) + t by omega, pow_add]
  exact mul_dvd_mul h1 (ha i k)

theorem deltaB_add (z : Fl p) (c : ℕ) (γ : Γ p) {n : ℕ} (B : Matrix (Fin n) (Fin n) (Fl p))
    (G G' : Fin n → ℤ → Fl p) (j : Fin n) :
    DeltaB z c γ B (G + G') j = DeltaB z c γ B G j + DeltaB z c γ B G' j := by
  unfold DeltaB
  simp only [Pi.add_apply, actH_add, smul_add, Finset.sum_add_distrib]
  abel

theorem deltaB_zero (z : Fl p) (c : ℕ) (γ : Γ p) {n : ℕ} (B : Matrix (Fin n) (Fin n) (Fl p)) (j : Fin n) :
    DeltaB z c γ B 0 j = 0 := by
  unfold DeltaB
  simp [actH_zero]

theorem eSer_deltaB_of_isZeta {z : Fl p} (hz : IsZeta z) (c : ℕ) (γ : Γ p) {n : ℕ} {B : Matrix (Fin n) (Fin n) (Fl p)}
    (hBE : ∀ i j, B i j ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p)) {G : Fin n → ℤ → Fl p} (hG : ∀ i, IsFixedFieldSeries z (G i)) (j : Fin n) :
    IsFixedFieldSeries z (DeltaB z c γ B G j) :=
  eSer_sub (eSer_finset_sum _ _ fun i _ => eSer_smul₂ (hBE i j) (eSer_actH_of_isZeta hz c γ (hG i))) (hG j)

end
end ArtinGaloisProofs.gap178k

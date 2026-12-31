import ArtinConjecture.GaloisFields.PadicHodgeTheory.NeumannSeries.ThetaExpansion
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.gap178k
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem completedCircleAction_inv {z : Fl p} (hz : IsZeta z) (γ : Γ p) (f : ℤ → Fl p) : completedCircleAction z γ (completedCircleAction z γ⁻¹ f) = f := by
  funext n
  have e := ArtinGaloisProofs.CircleCohomologyDescent.ratio_zpow hz γ γ⁻¹ n
  rw [mul_inv_cancel, ArtinGaloisProofs.CyclotomicDescentTrace.ratio_one hz (ArtinGaloisProofs.CyclotomicDescentTrace.chi_of_mem (kerEps (p := p)).one_mem), one_zpow,
    Units.val_one] at e
  simp only [completedCircleAction, map_mul]
  rw [← σF_mul, mul_inv_cancel, σF_one, mul_assoc, ← e, mul_one]

theorem actH_mem_of_closed {z : Fl p} (c : ℕ) (γ : Γ p) (Sr : (ℤ → Fl p) → Prop)
    (hadd : ∀ f g, Sr f → Sr g → Sr (f + g) ∧ Sr (f - g)) (hg : ∀ f, Sr f → Sr (completedCircleAction z γ f))
    (hx : ∀ (k : ℕ) f, Sr f → Sr (completedCircleMulXPow z k f)) (hn : ∀ (j : ℕ) f, Sr f → Sr ((j : Fl p) • f))
    {f : ℤ → Fl p} (hf : Sr f) : Sr (twistedTruncatedAction z c γ f) := by
  have h0 : Sr 0 := by simpa using (hadd f f hf hf).2
  unfold twistedTruncatedAction
  generalize Finset.range ((ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ γ).appr c + 1) = s
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hadd _ _ (hn _ _ (hx _ _ (hg _ hf))) ih).1

theorem pow_pred_bounds_of_seven_le (hp : 7 ≤ p) {m : ℕ} (hm : 2 ≤ m) :
    7 ≤ p ^ (m - 1) ∧ 7 * p ^ (m - 1) ≤ p ^ m ∧ 3 * (p - 1) ≤ p ^ m := by
  have e : p ^ m = p * p ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h1 : p ≤ p ^ (m - 1) := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨by omega, by rw [e]; exact Nat.mul_le_mul_right _ hp, ?_⟩
  have h2 : 3 * (p - 1) ≤ 3 * p := by omega
  have h3 : 3 * p ≤ p * p ^ (m - 1) := by nlinarith
  rw [e]; omega

end
end ArtinGaloisProofs.gap178k

import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.Cells
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.Assembly
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.RootsOfUnityNorms.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.RootsOfUnityNorms.ValuationCounting

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.W
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_isPrimitiveRoot_prime_pow (e : ℕ) : ∃ ζ : ℂ_[p], IsPrimitiveRoot ζ (p ^ e) := by
  have hpos : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (p ^ e) ℂ_[p])
    (Polynomial.degree_cyclotomic_pos (p ^ e) ℂ_[p] hpos).ne'
  exact ⟨z, (Polynomial.isRoot_cyclotomic_iff_charZero hpos).1 hz⟩

theorem norm_primitiveRoot_pow_sub_one_le {e : ℕ} {ζ : ℂ_[p]} (h : IsPrimitiveRoot ζ (p ^ e)) {ρ : ℝ} (hρ : ρ ≤ rho p e)
    {a : ℕ} (ha : a < p ^ e) : ‖ζ ^ a - 1‖ ≤ P p ρ := by
  rcases Nat.eq_zero_or_pos a with rfl | hpos
  · simp [(P_pos p _).le]
  rw [(AbsoluteGrothendieck.ScaledProcyclicMoments.RootsOfUnityNorms.rho_main (p := p)) e ζ h a hpos ha, P, neg_div]
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) ?_
  have : ρ ≤ rho p (e - padicValNat p a) := hρ.trans (rho_anti p (Nat.sub_le _ _))
  unfold rho at this
  linarith

theorem appr_mod_pow_of_le {e e' : ℕ} (he : e ≤ e') (x : ℤ_[p]) : ap p e' x % p ^ e = ap p e x := by
  have : NeZero (p ^ e') := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold ap
  rw [← PadicInt.cast_toZModPow e e' he x, ZMod.cast_eq_val, ZMod.val_natCast]

theorem sum_choose_smul_X_pow (a N : ℕ) (ha : a < N) :
    ∑ k ∈ Finset.range N, ((a.choose k : ℕ) : ℂ_[p]) • (X : ℂ_[p][X]) ^ k = (1 + X) ^ a := by
  ext j
  rw [finsetSum_coeff, coeff_one_add_X_pow]
  simp only [coeff_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hj
  · rfl
  · rw [Finset.mem_range, not_lt] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

theorem levelBinomialFunction_eq_sum_modByMonic {e e' : ℕ} (he : e ≤ e') (om : ℂ_[p][X]) (hm : om.Monic)
    (hom : om = (1 + X) ^ (p ^ e) - 1) (hdeg : om.natDegree = p ^ e) (k : ℕ) (x : ℤ_[p]) :
    levelBinomialFunction p e k x = ∑ k' ∈ Finset.range (p ^ e'), (X ^ k' %ₘ om).coeff k * levelBinomialFunction p e' k' x := by
  set a' := ap p e' x
  have ha' : a' < p ^ e' := ap_lt p e' x
  have hsum : ∑ k' ∈ Finset.range (p ^ e'), (X ^ k' %ₘ om).coeff k * levelBinomialFunction p e' k' x =
      ((1 + X) ^ a' %ₘ om).coeff k := by
    rw [← sum_choose_smul_X_pow p a' _ ha', ← modByMonicHom_apply, map_sum, finsetSum_coeff]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [map_smul, modByMonicHom_apply, coeff_smul, smul_eq_mul, mul_comm]
    rfl
  rw [hsum]
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos _
  have hmod : (1 + X : ℂ_[p][X]) ^ a' %ₘ om = (1 + X) ^ (ap p e x) := by
    have hdvd : om ∣ (1 + X : ℂ_[p][X]) ^ a' - (1 + X) ^ (ap p e x) := by
      have hsplit : a' = ap p e x + p ^ e * (a' / p ^ e) := by
        rw [← appr_mod_pow_of_le p he x]; exact (Nat.mod_add_div a' (p ^ e)).symm
      rw [hsplit, pow_add, pow_mul, ← mul_sub_one, hom]
      exact Dvd.dvd.mul_left (by simpa using sub_dvd_pow_sub_pow ((1 + X : ℂ_[p][X]) ^ p ^ e) 1 (a' / p ^ e)) _
    have h0 : ((1 + X : ℂ_[p][X]) ^ a' - (1 + X) ^ (ap p e x)) %ₘ om = 0 :=
      (modByMonic_eq_zero_iff_dvd hm).2 hdvd
    rw [sub_modByMonic, sub_eq_zero] at h0
    rw [h0, modByMonic_eq_self_iff hm, degree_eq_natDegree hm.ne_zero, hdeg]
    have hm1 : ((1 + X : ℂ_[p][X]) ^ ap p e x).Monic := by
      rw [add_comm, ← C_1]; exact (monic_X_add_C 1).pow _
    have hnd : ((1 + X : ℂ_[p][X]) ^ ap p e x).natDegree = ap p e x := by
      rw [add_comm, ← C_1, natDegree_pow, natDegree_X_add_C, mul_one]
    rw [degree_eq_natDegree hm1.ne_zero, hnd]; exact_mod_cast ap_lt p e x
  rw [hmod, coeff_one_add_X_pow]
  rfl

theorem nonneg_of_BB {ι : Type} [Fintype ι] {μ : Dist p (Lat p ι)} {e : ℕ} {ρ c : ℝ}
    (h : BB p μ e ρ c) : 0 ≤ c := by
  have := h (fun _ => 0) (fun _ => pow_pos (Fact.out : p.Prime).pos _)
    (LocallyConstant.const _ 1) (fun x => by simp [tens, levelBinomialFunction])
  exact le_trans (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => (P_pos p _).le)) this

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.W

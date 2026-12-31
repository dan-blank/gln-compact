import ArtinConjecture.GaloisFields.LFunctions.BracketIntegral.MovingLines
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.EmptyConfigurationTerm
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

section places
variable {B : Places} (hm : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.HasBoundedNormMultiplicity)
include hm hB

lemma bar_bar_and_placeNorm_and_place_and_two_le (p : B.P) : bar (bar p) = p ∧ nm (bar p) = nm p ∧ pl (bar p) = pl p ∧ 2 ≤ nm p := (hm B hB).1 p
lemma one_le_nm₂ (p : B.P) : (1 : ℝ) ≤ nm p := by
  exact_mod_cast le_trans one_le_two (bar_bar_and_placeNorm_and_place_and_two_le hm hB p).2.2.2
lemma norm_sh (a : B.P → ℂ) (w : ℂ) (p : B.P) : ‖sh a w p‖ = ‖a p‖ * (nm p : ℝ) ^ (-w.re) := by
  have h : (0 : ℝ) < nm p := lt_of_lt_of_le one_pos (one_le_nm₂ hm hB p)
  rw [sh, norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos h, Complex.neg_re]
lemma norm_sh_mono (a : B.P → ℂ) {r : ℝ} {w : ℂ} (h : r ≤ w.re) (p : B.P) :
    ‖sh a w p‖ ≤ ‖a p‖ * (nm p : ℝ) ^ (-r) := by
  rw [norm_sh hm hB]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_nm₂ hm hB p) (by linarith)) (norm_nonneg _)
lemma sh_sh (a : B.P → ℂ) (u v : ℂ) : sh (sh a u) v = sh a (u + v) := by
  funext p
  have h : (nm p : ℂ) ≠ 0 := by have := (bar_bar_and_placeNorm_and_place_and_two_le hm hB p).2.2.2; exact_mod_cast (by omega : nm p ≠ 0)
  simp only [sh, neg_add, Complex.cpow_add _ _ h]; ring
lemma st_sh (a : B.P → ℂ) (u : ℂ) : st (sh a u) = sh (st a) (conj u) := by
  funext p
  simp only [st, sh, map_mul, (bar_bar_and_placeNorm_and_place_and_two_le hm hB p).2.1]
  congr 1
  rw [← map_neg (starRingEnd ℂ), Complex.cpow_conj _ _ (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm)]
  simp
def barEquiv : B.P ≃ B.P := Function.Involutive.toPerm bar fun p => (bar_bar_and_placeNorm_and_place_and_two_le hm hB p).1
lemma pairing_star_star (a a' : B.P → ℂ) : pr (st a) (st a') = conj (pr a a') := by
  unfold pr
  rw [Complex.conj_tsum, ← (barEquiv hm hB).tsum_eq]
  refine tsum_congr fun p => ?_
  simp [barEquiv, st, Function.Involutive.toPerm, (bar_bar_and_placeNorm_and_place_and_two_le hm hB p).1]
lemma finite_len (t : ℝ) : {μ : B.P →₀ ℕ | (len μ : ℝ) ≤ t}.Finite := ((hm B hB).2.1 t).2

end places

section comb
variable {B : Places} {S : Type} [Fintype S]
def comb (cf : S → ℂ) (d : S → B.P → ℂ) (w : S → ℂ) : B.P → ℂ := fun p => ∑ s, cf s * sh (d s) (w s) p

structure IsBoundedSquareSummableDatum (ϑ M L x₀ : ℝ) (d : B.P → ℂ) : Prop where
  bd : ∀ p, ‖d p‖ ≤ M * (nm p : ℝ) ^ (-ϑ)
  summ : Summable fun p => ‖sh d (x₀ : ℂ) p‖ ^ 2
  nsq : nsq (sh d (x₀ : ℂ)) ≤ L

variable (hm : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.HasBoundedNormMultiplicity) {cf : S → ℂ} (hcf : ∀ s, ‖cf s‖ ≤ 1) {d : S → B.P → ℂ} {ϑ M L x₀ : ℝ}
  (hd : ∀ s, IsBoundedSquareSummableDatum ϑ M L x₀ (d s))
include hm hB hcf hd

lemma comb_bd {w : S → ℂ} {r : ℝ} (hw : ∀ s, r ≤ (w s).re) (p : B.P) :
    ‖comb cf d w p‖ ≤ Fintype.card S * M * (nm p : ℝ) ^ (-ϑ - r) := by
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_card_nsmul _ _ (M * (nm p : ℝ) ^ (-ϑ - r)) fun s _ => ?_) ?_)
  · rw [norm_mul, sub_eq_add_neg (-ϑ), Real.rpow_add (lt_of_lt_of_le one_pos (one_le_nm₂ hm hB p)), ← mul_assoc]
    refine ((mul_le_of_le_one_left (norm_nonneg _) (hcf s)).trans (norm_sh_mono hm hB (d s) (hw s) p)).trans ?_
    exact mul_le_mul_of_nonneg_right ((hd s).bd p) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · simp [mul_assoc]

lemma normSq_shift_comb_le {w : S → ℂ} {x : ℝ} (hw : ∀ s, x₀ ≤ (w s).re + x) :
    Summable (fun p => ‖sh (comb cf d w) (x : ℂ) p‖ ^ 2) ∧
      nsq (sh (comb cf d w) (x : ℂ)) ≤ (Fintype.card S : ℝ) ^ 2 * L := by
  have hle : ∀ p, ‖sh (comb cf d w) (x : ℂ) p‖ ^ 2 ≤ Fintype.card S * ∑ s, ‖sh (d s) (x₀ : ℂ) p‖ ^ 2 := by
    intro p
    have e : sh (comb cf d w) (x : ℂ) p = ∑ s, cf s * sh (d s) (w s + x) p := by
      simp only [← sh_sh hm hB]
      simp [comb, sh, Finset.sum_mul, mul_assoc]
    rw [e]
    have h1 : ‖∑ s, cf s * sh (d s) (w s + x) p‖ ≤ ∑ s, ‖sh (d s) (x₀ : ℂ) p‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hcf s)).trans ?_
      rw [norm_sh hm hB, norm_sh hm hB]
      simp only [add_re, ofReal_re]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (one_le_nm₂ hm hB p) (by linarith [hw s])) (norm_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun s => ‖sh (d s) (x₀ : ℂ) p‖)
  have hs := (summable_sum fun s (_ : s ∈ Finset.univ) => (hd s).summ).mul_left (Fintype.card S : ℝ)
  have hs' := Summable.of_nonneg_of_le (fun p => sq_nonneg _) hle hs
  refine ⟨hs', (hs'.tsum_le_tsum hle hs).trans ?_⟩
  rw [tsum_mul_left, Summable.tsum_finsetSum fun s _ => (hd s).summ, sq, mul_assoc]
  gcongr
  refine (Finset.sum_le_card_nsmul _ _ L fun s _ => (hd s).nsq).trans (le_of_eq ?_)
  simp

omit hcf hd in
lemma comb_diff {w : ℂ → S → ℂ} {z : ℂ} (hw : ∀ s, DifferentiableAt ℂ (fun z => w z s) z) (p : B.P) :
    DifferentiableAt ℂ (fun z => comb cf d (w z) p) z := by
  have h : (nm p : ℂ) ≠ 0 := by have := (bar_bar_and_placeNorm_and_place_and_two_le hm hB p).2.2.2; exact_mod_cast (by omega : nm p ≠ 0)
  simp only [comb, sh]
  exact DifferentiableAt.fun_sum fun s _ => (((hw s).neg.const_cpow (Or.inl h)).const_mul _).const_mul _

omit hcf hd in
lemma comb_cont {U : Type} [TopologicalSpace U] {w : U → S → ℂ} (hw : ∀ s, Continuous fun u => w u s) (p : B.P) :
    Continuous fun u => comb cf d (w u) p := by
  have h : (nm p : ℂ) ≠ 0 := by have := (bar_bar_and_placeNorm_and_place_and_two_le hm hB p).2.2.2; exact_mod_cast (by omega : nm p ≠ 0)
  simp only [comb, sh]
  exact continuous_finsetSum _ fun s _ => continuous_const.mul (continuous_const.mul ((hw s).neg.const_cpow (Or.inl h)))
end comb
end ArtinGaloisProofs.EmptyConfigurationTerm

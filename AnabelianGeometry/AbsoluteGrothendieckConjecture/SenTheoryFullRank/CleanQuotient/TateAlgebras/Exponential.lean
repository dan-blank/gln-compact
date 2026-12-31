import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TateAlgebras.TateAlgebra
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.BaseData

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] {σ : Type}
  [Fintype σ] [DecidableEq σ]

theorem tateAlgebras_lemma31 (p : ℕ) [Fact p.Prime] : 0 < expConvergenceRadius p := by
  have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact Real.rpow_pos_of_pos this _

theorem tateAlgebras_lemma30 (p : ℕ) [Fact p.Prime] : expConvergenceRadius p ≤ 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine Real.rpow_le_one_of_one_le_of_nonpos hp1.le ?_
  rw [neg_div]
  exact neg_nonpos.mpr (div_nonneg zero_le_one (by linarith))

theorem tateAlgebras_lemma29 (p : ℕ) [Fact p.Prime] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹) {m : ℕ}
    (hm : ¬ p ∣ m) : ‖(m : K)‖ = 1 := by
  have hpp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one K m) ?_
  by_contra h
  rw [not_le] at h
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hpp).2 hm)
  have hC : (a : K) * (p : K) + (b : K) * (m : K) = 1 := by
    have := congrArg (Int.cast : ℤ → K) hab
    push_cast at this
    exact this
  have h1 : ‖(a : K) * (p : K)‖ < 1 := by
    rw [norm_mul, hp]
    calc ‖(a : K)‖ * (p : ℝ)⁻¹ ≤ 1 * (p : ℝ)⁻¹ := by
          gcongr; exact IsUltrametricDist.norm_intCast_le_one K a
      _ < 1 := by rw [one_mul]; exact inv_lt_one_of_one_lt₀ hp1
  have h2 : ‖(b : K) * (m : K)‖ < 1 := by
    rw [norm_mul]
    calc ‖(b : K)‖ * ‖(m : K)‖ ≤ 1 * ‖(m : K)‖ := by
          gcongr; exact IsUltrametricDist.norm_intCast_le_one K b
      _ < 1 := by rw [one_mul]; exact h
  have := IsUltrametricDist.norm_add_le_max ((a : K) * (p : K)) ((b : K) * (m : K))
  rw [hC, norm_one] at this
  exact absurd this (not_le.2 (max_lt h1 h2))

theorem tateAlgebras_lemma26 (p : ℕ) [Fact p.Prime] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹) (n : ℕ) (hn : 1 ≤ n) :
    expConvergenceRadius p ^ (n - 1) ≤ ‖((n.factorial : ℕ) : K)‖ := by
  have hpp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hdec := Nat.ordProj_mul_ordCompl_eq_self n.factorial p
  have hnd := Nat.not_dvd_ordCompl hpp hne
  have hv : n.factorial.factorization p = padicValNat p n.factorial :=
    Nat.factorization_def _ hpp
  have hnorm : ‖(n.factorial : K)‖ = (p : ℝ) ^ (-(padicValNat p n.factorial : ℝ)) := by
    conv_lhs => rw [← hdec]
    rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, hp, tateAlgebras_lemma29 p hp hnd,
      mul_one, hv, Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]
  have hom : expConvergenceRadius p ^ (n - 1) = (p : ℝ) ^ (-((n - 1 : ℕ) : ℝ) / ((p : ℝ) - 1)) := by
    rw [expConvergenceRadius, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [hnorm, hom]
  apply Real.rpow_le_rpow_of_exponent_le hp1.le
  have hlt := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (n := n) (by omega)
  have hle : (p - 1) * padicValNat p n.factorial ≤ n - 1 := by omega
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hpp.one_lt.le]; simp
  have hle' : ((p : ℝ) - 1) * (padicValNat p n.factorial : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    rw [← hcast]; exact_mod_cast hle
  have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ hpos]
  linarith

theorem tateAlgebras_lemma27 (p : ℕ) [Fact p.Prime] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹) (n : ℕ) :
    expConvergenceRadius p ^ n ≤ ‖((n.factorial : ℕ) : K)‖ := by
  rcases Nat.eq_zero_or_pos n with h0 | h1
  · subst h0; simp
  · exact (pow_le_pow_of_le_one (tateAlgebras_lemma31 p).le (tateAlgebras_lemma30 p) (Nat.sub_le n 1)).trans
      (tateAlgebras_lemma26 p hp n h1)

theorem tateAlgebras_lemma13 (p : ℕ) [Fact p.Prime] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {R : Type} [NormedCommRing R] [NormedAlgebra K R] [NormOneClass R] (y : R) (k : ℕ) :
    ‖((k.factorial : K)⁻¹) • y ^ k‖ ≤ (‖y‖ / expConvergenceRadius p) ^ k := by
  have hom := tateAlgebras_lemma31 p
  rw [norm_smul, norm_inv, div_pow, div_eq_inv_mul]
  exact mul_le_mul (inv_anti₀ (pow_pos hom k) (tateAlgebras_lemma27 p hp k)) (norm_pow_le y k)
    (norm_nonneg _) (inv_nonneg.2 (pow_pos hom k).le)

theorem tateAlgebras_lemma14 (p : ℕ) [Fact p.Prime] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {R : Type} [NormedCommRing R] [NormedAlgebra K R] [NormOneClass R] (y : R)
    (hy : ‖y‖ < expConvergenceRadius p) (m : ℕ) :
    ‖(((m + 1).factorial : K)⁻¹) • y ^ (m + 1)‖ ≤ ‖y‖ := by
  have hom := tateAlgebras_lemma31 p
  have hf := tateAlgebras_lemma26 (K := K) p hp (m + 1) (by omega)
  rw [Nat.add_sub_cancel] at hf
  have hq0 : 0 ≤ ‖y‖ / expConvergenceRadius p := div_nonneg (norm_nonneg y) hom.le
  have hq1 : ‖y‖ / expConvergenceRadius p ≤ 1 := ((div_lt_one hom).2 hy).le
  rw [norm_smul, norm_inv]
  calc ‖(((m + 1).factorial : ℕ) : K)‖⁻¹ * ‖y ^ (m + 1)‖
      ≤ (expConvergenceRadius p ^ m)⁻¹ * ‖y‖ ^ (m + 1) :=
        mul_le_mul (inv_anti₀ (pow_pos hom m) hf) (norm_pow_le y _) (norm_nonneg _)
          (inv_nonneg.2 (pow_pos hom m).le)
    _ = ‖y‖ * (‖y‖ / expConvergenceRadius p) ^ m := by rw [div_pow, pow_succ]; ring
    _ ≤ ‖y‖ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hq0 hq1) (norm_nonneg y)
    _ = ‖y‖ := mul_one _

theorem tateAlgebras_lemma7 (p : ℕ) [Fact p.Prime] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {R : Type} [NormedCommRing R] [NormedAlgebra K R] [NormOneClass R] (y : R)
    (hy : ‖y‖ < expConvergenceRadius p) :
    Summable fun k : ℕ => ‖((k.factorial : K)⁻¹) • y ^ k‖ := by
  have hom := tateAlgebras_lemma31 p
  exact Summable.of_nonneg_of_le (fun k => norm_nonneg _) (tateAlgebras_lemma13 p hp y)
    (summable_geometric_of_lt_one (div_nonneg (norm_nonneg y) hom.le) ((div_lt_one hom).2 hy))

section Banach

variable (p : ℕ) [Fact p.Prime] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹)
  {R : Type} [NormedCommRing R] [NormedAlgebra K R] [IsUltrametricDist R] [NormOneClass R]
  [CompleteSpace R]

def tateAlgebrasDef1 (y : R) : R := ∑' k : ℕ, ((k.factorial : K)⁻¹) • y ^ k

include hp

theorem tateAlgebras_lemma10 (y : R) (hy : ‖y‖ < expConvergenceRadius p) :
    Summable fun k : ℕ => ((k.factorial : K)⁻¹) • y ^ k :=
  (tateAlgebras_lemma7 p hp y hy).of_norm

theorem tateAlgebras_lemma11 : tateAlgebrasDef1 (K := K) (0 : R) = 1 := by
  unfold tateAlgebrasDef1
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    rw [zero_pow hk, smul_zero]

theorem tateAlgebras_lemma1 (y z : R) (hy : ‖y‖ < expConvergenceRadius p) (hz : ‖z‖ < expConvergenceRadius p) :
    tateAlgebrasDef1 (K := K) (y + z) = tateAlgebrasDef1 (K := K) y * tateAlgebrasDef1 (K := K) z := by
  unfold tateAlgebrasDef1
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (tateAlgebras_lemma7 p hp y hy)
    (tateAlgebras_lemma7 p hp z hz)]
  refine tsum_congr fun n => ?_
  rw [(Commute.all y z).add_pow', Finset.smul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  subst hq
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← Nat.cast_smul_eq_nsmul K, smul_smul]
  congr 1
  have key : ((q.1 + q.2).factorial : K) =
      ((q.1 + q.2).choose q.1 : K) * (q.1.factorial * q.2.factorial) := by
    rw [Nat.choose_symm_add, ← mul_assoc]
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial q.1 q.2).symm
  have h1 : (((q.1 + q.2).choose q.1 : ℕ) : K) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  have h2 : ((q.1.factorial : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h3 : ((q.2.factorial : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [key]
  field_simp

theorem tateAlgebras_lemma9 (y : R) (hy : ‖y‖ < expConvergenceRadius p) :
    ‖tateAlgebrasDef1 (K := K) y - 1‖ ≤ ‖y‖ := by
  have hs := tateAlgebras_lemma10 p hp y hy
  unfold tateAlgebrasDef1
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_left]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg y)
    fun k => tateAlgebras_lemma14 p hp y hy k

theorem tateAlgebras_lemma6 (y : R) (hy : ‖y‖ < expConvergenceRadius p) : ‖tateAlgebrasDef1 (K := K) y‖ = 1 := by
  have h1 : ‖tateAlgebrasDef1 (K := K) y - 1‖ < ‖(1 : R)‖ := by
    rw [norm_one]
    exact (tateAlgebras_lemma9 p hp y hy).trans_lt (hy.trans_le (tateAlgebras_lemma30 p))
  have h2 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne
  rw [sub_add_cancel, max_eq_right h1.le, norm_one] at h2
  exact h2

theorem tateAlgebras_lemma4 {R' : Type} [NormedCommRing R'] [NormedAlgebra K R'] [IsUltrametricDist R']
    [NormOneClass R'] [CompleteSpace R'] (φ : R →+* R') (hφ : ∀ (c : K) (x : R), φ (c • x) = c • φ x)
    (hb : ∀ x, ‖φ x‖ ≤ ‖x‖) (y : R) (hy : ‖y‖ < expConvergenceRadius p) :
    φ (tateAlgebrasDef1 (K := K) y) = tateAlgebrasDef1 (K := K) (φ y) := by
  have hc : Continuous φ :=
    AddMonoidHomClass.continuous_of_bound φ 1 fun x => by rw [one_mul]; exact hb x
  have hs := (tateAlgebras_lemma10 p hp y hy).hasSum.map φ hc
  unfold tateAlgebrasDef1
  rw [← hs.tsum_eq]
  refine tsum_congr fun k => ?_
  simp only [Function.comp_apply, hφ, map_pow]

end Banach

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U

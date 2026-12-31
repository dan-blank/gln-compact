import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.PolydiscBundle
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.BinomialSeries.Properties

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG

open MvPowerSeries Finsupp AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄

noncomputable section

variable {Cp : Type} [NontriviallyNormedField Cp]

def invariantDerivationCoeff : Fin 1 → MvPowerSeries (Fin 1) Cp := fun _ => 1 + X 0

theorem invariantDerivation_apply (f : MvPowerSeries (Fin 1) Cp) :
    vectorFieldDerivation invariantDerivationCoeff f = (1 + X 0) * pderiv (R := Cp) 0 f := by
  simp [vectorFieldDerivation, powerSeriesPartialDeriv, invariantDerivationCoeff]

def mulInvariantDerivation : Derivation Cp (MvPowerSeries (Fin 1) Cp) (MvPowerSeries (Fin 1) Cp) :=
  vectorFieldDerivation invariantDerivationCoeff

theorem mulInvariantDerivation_apply (f : MvPowerSeries (Fin 1) Cp) :
    mulInvariantDerivation f = (1 + X 0) * pderiv (R := Cp) 0 f :=
  invariantDerivation_apply f

def mulFormalLog : MvPowerSeries (Fin 1) Cp :=
  fun I => if I 0 = 0 then 0 else (-1) ^ (I 0 + 1) / (I 0 : Cp)

theorem mulFormalLog_coeff (I : Fin 1 →₀ ℕ) :
    coeff I (mulFormalLog (Cp := Cp)) = if I 0 = 0 then 0 else (-1) ^ (I 0 + 1) / (I 0 : Cp) := rfl

theorem mulFormalLog_coeff_single (n : ℕ) :
    coeff (single 0 n) (mulFormalLog (Cp := Cp)) =
      if n = 0 then 0 else (-1) ^ (n + 1) / (n : Cp) := by
  rw [mulFormalLog_coeff, single_eq_same]

theorem mulFormalLog_const : constantCoeff (mulFormalLog (Cp := Cp)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, mulFormalLog_coeff]
  simp

theorem mulFormalLog_lin : coeff (single 0 1) (mulFormalLog (Cp := Cp)) = 1 := by
  rw [mulFormalLog_coeff_single]
  norm_num

theorem mulInvariantDerivation_log [CharZero Cp] : mulInvariantDerivation (mulFormalLog (Cp := Cp)) = 1 := by
  classical
  rw [mulInvariantDerivation_apply]
  refine finOne_ext_coeff_single fun n => ?_
  rw [coeff_one_add_X_mul_pderiv₂, mulFormalLog_coeff_single, mulFormalLog_coeff_single, coeff_one]
  rcases n with _ | m
  · simp
  · have h1 : ((m : Cp) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
    have h2 : ((m : Cp) + 1 + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, single_eq_zero]
    push_cast
    field_simp
    ring

section Norm

variable [IsUltrametricDist Cp] {p : ℕ} [hpF : Fact p.Prime]

theorem norm_natCast_eq_one_of_norm_prime_lt_one (hp : ‖(p : Cp)‖ < 1) {m : ℕ} (hm : ¬ p ∣ m) : ‖(m : Cp)‖ = 1 := by
  have hc : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hpF.out).2 hm
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hc
  have h1 : (u : Cp) * p + (v : Cp) * m = 1 := by
    have := congrArg (fun z : ℤ => (z : Cp)) huv
    push_cast at this
    exact this
  have hu : ‖(u : Cp) * p‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_intCast_le_one Cp u)) hp
  have hmax := IsUltrametricDist.norm_add_le_max ((u : Cp) * p) ((v : Cp) * m)
  rw [h1, norm_one] at hmax
  have hv : 1 ≤ ‖(v : Cp) * m‖ := by
    rcases le_max_iff.1 hmax with h | h
    · exact absurd h (not_le.2 hu)
    · exact h
  rw [norm_mul] at hv
  have hv1 := IsUltrametricDist.norm_intCast_le_one Cp v
  have hm1 := IsUltrametricDist.norm_natCast_le_one Cp m
  refine le_antisymm hm1 ?_
  nlinarith [norm_nonneg (v : Cp), norm_nonneg (m : Cp)]

theorem inv_norm_natCast_le_self (hp : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {k : ℕ} (hk : k ≠ 0) :
    ‖(k : Cp)‖⁻¹ ≤ k := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk p hpF.out.ne_one
  have hp1 : ‖(p : Cp)‖ < 1 := by
    rw [hp]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hpF.out.one_lt)
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hk (by simp)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
  push_cast
  rw [norm_mul, norm_pow, hp, norm_natCast_eq_one_of_norm_prime_lt_one hp1 hm, mul_one, inv_pow, inv_inv]
  exact le_mul_of_one_le_right (by positivity) hm1

theorem mulFormalLog_coeff_norm (hp : ‖(p : Cp)‖ = (p : ℝ)⁻¹) (I : Fin 1 →₀ ℕ) :
    ‖coeff I (mulFormalLog (Cp := Cp))‖ ≤ I 0 := by
  rw [mulFormalLog_coeff]
  split_ifs with h
  · simp
  · rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div]
    exact inv_norm_natCast_le_self hp h

end Norm

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG

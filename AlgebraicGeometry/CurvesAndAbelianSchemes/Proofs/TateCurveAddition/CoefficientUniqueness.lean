import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.TateCurve.AdditionIdentityDefsKey

import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Parts.TateCurvePoint
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.EllipticCurves.TateCurve.EquationOfDefectVanishing
namespace FermatProofs.TateCoefficientUniqueness

universe u_1

namespace TateCurve
p2m_export "TateCurve" "auxiliaryUnit norm_auxiliaryUnit auxiliaryUnit_ne_one auxiliaryEvalRows symSumNum symProdNum OffLattice OffLattice.zpow_mul OffLattice.inv AddParams AddParams.swap addDefectSum addDefectSum_q_mul_left nodal_symSum offLattice_of_norm_eq_one specTail specAlpha specGamma summable_norm_a₄Series summable_norm_a₆Series summable_norm_xSeries summable_norm_ySeries ne_zero_of_one_lt_norm norm_lt_one_of_norm_mul_norm_lt_one norm_inv_lt_one_of_one_lt_norm tent tateXTerm_mul_Fz_eq_tent cauchyMul cauchyMul_zero cauchyMul_one qSeries_mul summable_norm_cauchyMul xCoeffFull xCoeffFull_zero xCoeffFull_succ yCoeffFull yCoeffFull_zero yCoeffFull_succ a₄Coeff a₄Coeff_zero a₄Coeff_succ a₆Coeff a₆Coeff_zero a₆Coeff_succ tateXTerm yfun pointX pointY term term_zero summable_term coeffSum b a₄ a₆ curve curve_a₁ curve_a₃ xDivTerm yDivTerm xCoeff yCoeff pointX_inv pointX_q_mul pointX_zpow_mul pointPsiTwo addDefectDiff DiffHyp ExpansionRegion addDefectSumCoeff psiCoeffFull addDefectDiffCoeff LatticeRep OnHalfLattice pointX_qExpansion pointY_qExpansion pointY_q_mul pointY_inv pointY_zpow_mul"
p2m_open "TateCurve~tsum_succ_prod_eq_tsum_divisors"

section GeneralRegrouping

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
variable {h : ℕ → K} {C : ℝ} {r : K}

private def pairTerm_A0 (h : ℕ → K) (r : K) (c : ℕ+ × ℕ+) : K :=
  h (c.2 : ℕ) * r ^ ((c.1 : ℕ) * (c.2 : ℕ))

private def sigmaTerm'_A0 (h : ℕ → K) (r : K)
    (x : (n : ℕ+) × {p // p ∈ (n : ℕ).divisorsAntidiagonal}) : K :=
  h x.2.1.2 * r ^ (x.2.1.1 * x.2.1.2)

private theorem norm_le_of_le_geometric_A0 (hC1 : 1 ≤ C)
    (hh : ∀ m : ℕ, 0 < m → ‖h m‖ ≤ C ^ m)
    {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ n.divisorsAntidiagonal) :
    ‖h p.2 * r ^ (p.1 * p.2)‖ ≤ C ^ n * ‖r‖ ^ n := by
  have hC0 : (0 : ℝ) ≤ C := zero_le_one.trans hC1
  obtain ⟨hmul, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have hyp466 : p.2 ∈ n.divisors := Nat.snd_mem_divisors_of_mem_antidiagonal hp
  have hyp467 : 0 < p.2 := Nat.pos_of_mem_divisors hyp466
  have hp2le : p.2 ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_divisors hyp466)
  rw [norm_mul, norm_pow, hmul]
  exact mul_le_mul ((hh p.2 hyp467).trans (pow_le_pow_right₀ hC1 hp2le)) le_rfl
    (pow_nonneg (norm_nonneg r) n) (pow_nonneg hC0 n)

private theorem summable_sigmaTerm'_A0 (hC1 : 1 ≤ C)
    (hh : ∀ m : ℕ, 0 < m → ‖h m‖ ≤ C ^ m) (hrC : ‖r‖ * C < 1) :
    Summable (sigmaTerm'_A0 h r) := by
  have hC0 : (0 : ℝ) ≤ C := zero_le_one.trans hC1
  have hs0 : (0 : ℝ) ≤ C * ‖r‖ := mul_nonneg hC0 (norm_nonneg r)
  have hs1 : C * ‖r‖ < 1 := by rwa [mul_comm] at hrC

  have hgeom : Summable fun n : ℕ => (n : ℝ) * (C * ‖r‖) ^ n := by
    have habs : ‖(C * ‖r‖ : ℝ)‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hs0]
    have := summable_pow_mul_geometric_of_norm_lt_one 1 habs
    simpa using this
  have hgeomP : Summable fun n : ℕ+ => ((n : ℕ) : ℝ) * (C * ‖r‖) ^ (n : ℕ) :=
    hgeom.comp_injective PNat.coe_injective
  apply Summable.of_norm
  rw [summable_sigma_of_nonneg (fun a => norm_nonneg _)]
  refine ⟨fun n => (hasSum_fintype _).summable, ?_⟩
  refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun x => norm_nonneg _)
    (fun n => ?_) hgeomP
  rw [tsum_fintype]
  calc ∑ x : {p // p ∈ ((n : ℕ)).divisorsAntidiagonal}, ‖sigmaTerm'_A0 h r ⟨n, x⟩‖
      = ∑ p ∈ ((n : ℕ)).divisorsAntidiagonal, ‖h p.2 * r ^ (p.1 * p.2)‖ := by
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach ((n : ℕ)).divisorsAntidiagonal fun p => ‖h p.2 * r ^ (p.1 * p.2)‖
    _ ≤ ∑ _p ∈ ((n : ℕ)).divisorsAntidiagonal, C ^ (n : ℕ) * ‖r‖ ^ (n : ℕ) :=
        Finset.sum_le_sum fun p hp => norm_le_of_le_geometric_A0 hC1 hh hp
    _ = ∑ _d ∈ ((n : ℕ)).divisors, C ^ (n : ℕ) * ‖r‖ ^ (n : ℕ) := by
        rw [Nat.sum_divisorsAntidiagonal' (f := fun _ _ => C ^ (n : ℕ) * ‖r‖ ^ (n : ℕ))]
    _ = (((n : ℕ)).divisors.card : ℝ) * (C ^ (n : ℕ) * ‖r‖ ^ (n : ℕ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n : ℕ) : ℝ) * (C ^ (n : ℕ) * ‖r‖ ^ (n : ℕ)) := by
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (pow_nonneg hC0 _) (pow_nonneg (norm_nonneg r) _))
        exact_mod_cast Nat.card_divisors_le_self (n : ℕ)
    _ = ((n : ℕ) : ℝ) * (C * ‖r‖) ^ (n : ℕ) := by rw [mul_pow]

private theorem summable_pairTerm_A0 (hC1 : 1 ≤ C)
    (hh : ∀ m : ℕ, 0 < m → ‖h m‖ ≤ C ^ m) (hrC : ‖r‖ * C < 1) :
    Summable (pairTerm_A0 h r) := by
  have hcomp : Summable (pairTerm_A0 h r ∘ ⇑sigmaAntidiagonalEquivProd) := by
    have hfun : pairTerm_A0 h r ∘ ⇑sigmaAntidiagonalEquivProd = sigmaTerm'_A0 h r := by
      funext x
      obtain ⟨n, ⟨⟨a, b⟩, hab⟩⟩ := x
      rfl
    rw [hfun]
    exact summable_sigmaTerm'_A0 hC1 hh hrC
  exact (Equiv.summable_iff sigmaAntidiagonalEquivProd).mp hcomp

private theorem tsum_pairTerm_eq_tsum_divisors_A0 (hC1 : 1 ≤ C)
    (hh : ∀ m : ℕ, 0 < m → ‖h m‖ ≤ C ^ m) (hrC : ‖r‖ * C < 1) :
    ∑' c : ℕ+ × ℕ+, pairTerm_A0 h r c
      = ∑' n : ℕ+, (∑ d ∈ (n : ℕ).divisors, h d) * r ^ (n : ℕ) := by
  have haux := summable_sigmaTerm'_A0 (r := r) hC1 hh hrC

  have htrans : ∑' c : ℕ+ × ℕ+, pairTerm_A0 h r c
      = ∑' x : (n : ℕ+) × {p // p ∈ (n : ℕ).divisorsAntidiagonal}, sigmaTerm'_A0 h r x := by
    rw [← Equiv.tsum_eq sigmaAntidiagonalEquivProd (pairTerm_A0 h r)]
    refine tsum_congr fun x => ?_
    obtain ⟨n, ⟨⟨a, b⟩, hab⟩⟩ := x
    rfl
  rw [htrans, Summable.tsum_sigma haux]
  refine tsum_congr fun n => ?_

  rw [tsum_fintype]
  calc ∑ x : {p // p ∈ ((n : ℕ)).divisorsAntidiagonal}, sigmaTerm'_A0 h r ⟨n, x⟩
      = ∑ p ∈ ((n : ℕ)).divisorsAntidiagonal, h p.2 * r ^ (p.1 * p.2) := by
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach ((n : ℕ)).divisorsAntidiagonal fun p => h p.2 * r ^ (p.1 * p.2)
    _ = ∑ p ∈ ((n : ℕ)).divisorsAntidiagonal, h p.2 * r ^ (n : ℕ) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]
    _ = (∑ p ∈ ((n : ℕ)).divisorsAntidiagonal, h p.2) * r ^ (n : ℕ) := by
        rw [Finset.sum_mul]
    _ = (∑ d ∈ ((n : ℕ)).divisors, h d) * r ^ (n : ℕ) := by
        rw [Nat.sum_divisorsAntidiagonal' (f := fun _ d => h d)]

private def succEquivPNat_A0 : ℕ ≃ ℕ+ where
  toFun n := n.succPNat
  invFun n := n.natPred
  left_inv n := Nat.natPred_succPNat n
  right_inv n := PNat.succPNat_natPred n

theorem tsum_succ_prod_eq_tsum_divisors (hC1 : 1 ≤ C)
    (hh : ∀ m : ℕ, 0 < m → ‖h m‖ ≤ C ^ m) (hrC : ‖r‖ * C < 1) :
    ∑' p : ℕ × ℕ, h (p.2 + 1) * r ^ ((p.1 + 1) * (p.2 + 1))
      = ∑' N : ℕ, (∑ d ∈ (N + 1).divisors, h d) * r ^ (N + 1) := by
  have hL : ∑' p : ℕ × ℕ, h (p.2 + 1) * r ^ ((p.1 + 1) * (p.2 + 1))
      = ∑' c : ℕ+ × ℕ+, pairTerm_A0 h r c := by
    rw [← Equiv.tsum_eq (Equiv.prodCongr succEquivPNat_A0 succEquivPNat_A0) (pairTerm_A0 h r)]
    refine tsum_congr fun p => ?_
    obtain ⟨a, b⟩ := p
    rfl
  have hR : ∑' N : ℕ, (∑ d ∈ (N + 1).divisors, h d) * r ^ (N + 1)
      = ∑' n : ℕ+, (∑ d ∈ (n : ℕ).divisors, h d) * r ^ (n : ℕ) := by
    rw [← Equiv.tsum_eq succEquivPNat_A0
      (fun n : ℕ+ => (∑ d ∈ (n : ℕ).divisors, h d) * r ^ (n : ℕ))]
    exact tsum_congr fun N => rfl
  rw [hL, hR]
  exact tsum_pairTerm_eq_tsum_divisors_A0 hC1 hh hrC

theorem summable_succ_prod (hC1 : 1 ≤ C)
    (hh : ∀ m : ℕ, 0 < m → ‖h m‖ ≤ C ^ m) (hrC : ‖r‖ * C < 1) :
    Summable fun p : ℕ × ℕ => h (p.2 + 1) * r ^ ((p.1 + 1) * (p.2 + 1)) := by
  have hsum := summable_pairTerm_A0 (r := r) hC1 hh hrC
  have hcomp : Summable (pairTerm_A0 h r ∘ ⇑(Equiv.prodCongr succEquivPNat_A0 succEquivPNat_A0)) :=
    (Equiv.summable_iff (Equiv.prodCongr succEquivPNat_A0 succEquivPNat_A0)).mpr hsum
  refine hcomp.congr fun p => ?_
  obtain ⟨a, b⟩ := p
  rfl

end GeneralRegrouping

section CoeffSumExpansion

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {q : K}

private theorem hasSum_term_succ_A0 (c : ℕ → ℕ) (hq : ‖q‖₊ < 1) (n : ℕ) :
    HasSum (fun m : ℕ => ((c (n + 1) : K)) * q ^ ((m + 1) * (n + 1))) (term c q (n + 1)) := by
  have hqn : ‖q ^ (n + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) (show ‖q‖ < 1 from hq) (Nat.succ_ne_zero n)
  have h2 := (hasSum_geometric_of_norm_lt_one hqn).mul_left ((c (n + 1) : K) * q ^ (n + 1))
  have hfun : (fun m : ℕ => (c (n + 1) : K) * q ^ (n + 1) * (q ^ (n + 1)) ^ m)
      = fun m : ℕ => ((c (n + 1) : K)) * q ^ ((m + 1) * (n + 1)) := by
    funext m
    rw [Nat.mul_comm (m + 1) (n + 1), pow_mul, pow_succ]
    ring
  rw [hfun] at h2
  have hval : (c (n + 1) : K) * q ^ (n + 1) * (1 - q ^ (n + 1))⁻¹ = term c q (n + 1) := by
    rw [term, div_eq_mul_inv]
    ring
  rwa [hval] at h2

theorem coeffSum_qExpansion (c : ℕ → ℕ) (hq : ‖q‖₊ < 1) :
    coeffSum c q = ∑' N : ℕ, (∑ d ∈ (N + 1).divisors, (c d : K)) * q ^ (N + 1) := by
  have hC1 : (1 : ℝ) ≤ 1 := le_refl 1
  have hh : ∀ m : ℕ, 0 < m → ‖((c m : ℕ) : K)‖ ≤ (1 : ℝ) ^ m := fun m _ => by
    rw [one_pow]; exact IsUltrametricDist.norm_natCast_le_one K (c m)
  have hrC : ‖q‖ * 1 < 1 := by rw [mul_one]; exact_mod_cast hq

  have hyp398 := tsum_succ_prod_eq_tsum_divisors (h := fun d => (c d : K)) (r := q) hC1 hh hrC
  have hdouble : Summable fun p : ℕ × ℕ => ((c (p.2 + 1) : K)) * q ^ ((p.1 + 1) * (p.2 + 1)) :=
    (summable_succ_prod (h := fun d => (c d : K)) (r := q) hC1 hh hrC).congr fun p => rfl
  have hGsum : Summable fun p : ℕ × ℕ => ((c (p.1 + 1) : K)) * q ^ ((p.2 + 1) * (p.1 + 1)) :=
    ((Equiv.summable_iff (Equiv.prodComm ℕ ℕ)).mpr hdouble).congr fun p => rfl

  have hA : coeffSum c q = ∑' n : ℕ, term c q (n + 1) := by
    rw [coeffSum, (summable_term c hq).tsum_eq_zero_add, term_zero, zero_add]
  have hB : ∑' n : ℕ, term c q (n + 1)
      = ∑' n : ℕ, ∑' m : ℕ, ((c (n + 1) : K)) * q ^ ((m + 1) * (n + 1)) :=
    tsum_congr fun n => ((hasSum_term_succ_A0 c hq n).tsum_eq).symm
  have hC : ∑' n : ℕ, ∑' m : ℕ, ((c (n + 1) : K)) * q ^ ((m + 1) * (n + 1))
      = ∑' p : ℕ × ℕ, ((c (p.1 + 1) : K)) * q ^ ((p.2 + 1) * (p.1 + 1)) :=
    (hGsum.tsum_prod).symm
  have hD : ∑' p : ℕ × ℕ, ((c (p.1 + 1) : K)) * q ^ ((p.2 + 1) * (p.1 + 1))
      = ∑' p : ℕ × ℕ, ((c (p.2 + 1) : K)) * q ^ ((p.1 + 1) * (p.2 + 1)) :=
    Equiv.tsum_eq (Equiv.prodComm ℕ ℕ)
      (fun p : ℕ × ℕ => ((c (p.2 + 1) : K)) * q ^ ((p.1 + 1) * (p.2 + 1)))
  rw [hA, hB, hC, hD]
  exact hyp398

variable {u : K}

theorem pointX_eq_tsum (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) (hu0 : u ≠ 0)
    (hu : ∀ n : ℤ, q ^ n * u ≠ 1) (hqu : ‖q * u‖₊ < 1) (hqu' : ‖q * u⁻¹‖₊ < 1) :
    pointX q u = ∑' N : ℕ, xCoeffFull u N * q ^ N := by
  have hsum : Summable fun N => xCoeffFull u N * q ^ N :=
    (summable_norm_xSeries hq hqu hqu').of_norm
  rw [hsum.tsum_eq_zero_add]
  simp only [xCoeffFull_zero, xCoeffFull_succ, pow_zero, mul_one]
  exact pointX_qExpansion hq0 hq hu0 hu hqu hqu'

theorem pointY_eq_tsum (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) (hu0 : u ≠ 0)
    (hu : ∀ n : ℤ, q ^ n * u ≠ 1) (hqu : ‖q * u‖₊ < 1) (hqu' : ‖q * u⁻¹‖₊ < 1) :
    pointY q u = ∑' N : ℕ, yCoeffFull u N * q ^ N := by
  have hsum : Summable fun N => yCoeffFull u N * q ^ N :=
    (summable_norm_ySeries hq hqu hqu').of_norm
  rw [hsum.tsum_eq_zero_add]
  simp only [yCoeffFull_zero, yCoeffFull_succ, pow_zero, mul_one]
  exact pointY_qExpansion hq0 hq hu0 hu hqu hqu'

theorem a₄_eq_tsum (hq : ‖q‖₊ < 1) : a₄ q = ∑' N : ℕ, a₄Coeff (K := K) N * q ^ N := by
  have hsum : Summable fun N => a₄Coeff (K := K) N * q ^ N := (summable_norm_a₄Series hq).of_norm
  rw [hsum.tsum_eq_zero_add]
  simp only [a₄Coeff_zero, a₄Coeff_succ, zero_mul, zero_add]
  have hexp : ∑' N : ℕ, (-(∑ d ∈ (N + 1).divisors, ((5 * d ^ 3 : ℕ) : K))) * q ^ (N + 1)
      = -(∑' N : ℕ, (∑ d ∈ (N + 1).divisors, ((5 * d ^ 3 : ℕ) : K)) * q ^ (N + 1)) := by
    rw [← tsum_neg]
    exact tsum_congr fun N => by rw [neg_mul]
  rw [hexp, ← coeffSum_qExpansion (fun n => 5 * n ^ 3) hq, a₄]

theorem a₆_eq_tsum (hq : ‖q‖₊ < 1) : a₆ q = ∑' N : ℕ, a₆Coeff (K := K) N * q ^ N := by
  have hsum : Summable fun N => a₆Coeff (K := K) N * q ^ N := (summable_norm_a₆Series hq).of_norm
  rw [hsum.tsum_eq_zero_add]
  simp only [a₆Coeff_zero, a₆Coeff_succ, zero_mul, zero_add]
  have hexp : ∑' N : ℕ, (-(∑ d ∈ (N + 1).divisors, ((b d : ℕ) : K))) * q ^ (N + 1)
      = -(∑' N : ℕ, (∑ d ∈ (N + 1).divisors, ((b d : ℕ) : K)) * q ^ (N + 1)) := by
    rw [← tsum_neg]
    exact tsum_congr fun N => by rw [neg_mul]
  rw [hexp, ← coeffSum_qExpansion b hq, a₆]

end CoeffSumExpansion

end TateCurve

set_option autoImplicit false

set_option linter.unusedSectionVars false

open scoped NNReal
open IsUltrametricDist Filter Finset

namespace TateCurve
p2m_export "TateCurve" "auxiliaryUnit norm_auxiliaryUnit auxiliaryUnit_ne_one auxiliaryEvalRows symSumNum symProdNum OffLattice OffLattice.zpow_mul OffLattice.inv AddParams AddParams.swap addDefectSum addDefectSum_q_mul_left nodal_symSum offLattice_of_norm_eq_one specTail specAlpha specGamma summable_norm_a₄Series summable_norm_a₆Series summable_norm_xSeries summable_norm_ySeries ne_zero_of_one_lt_norm norm_lt_one_of_norm_mul_norm_lt_one norm_inv_lt_one_of_one_lt_norm tent tateXTerm_mul_Fz_eq_tent cauchyMul cauchyMul_zero cauchyMul_one qSeries_mul summable_norm_cauchyMul xCoeffFull xCoeffFull_zero xCoeffFull_succ yCoeffFull yCoeffFull_zero yCoeffFull_succ a₄Coeff a₄Coeff_zero a₄Coeff_succ a₆Coeff a₆Coeff_zero a₆Coeff_succ tateXTerm yfun pointX pointY term term_zero summable_term coeffSum b a₄ a₆ curve curve_a₁ curve_a₃ xDivTerm yDivTerm xCoeff yCoeff pointX_inv pointX_q_mul pointX_zpow_mul pointPsiTwo addDefectDiff DiffHyp ExpansionRegion addDefectSumCoeff psiCoeffFull addDefectDiffCoeff LatticeRep OnHalfLattice pointX_qExpansion pointY_qExpansion pointY_q_mul pointY_inv pointY_zpow_mul"
p2m_open "TateCurve~tsum_succ_prod_eq_tsum_divisors"

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

section Uniqueness

private lemma coeff_sub_eq_zero_of_forall_lt {A Bc : ℕ → K} {ε : ℝ} {q₀ : K} (hq₀0 : q₀ ≠ 0)
    (hq₀1 : ‖q₀‖ < 1) (hq₀ε : ‖q₀‖ < ε)
    (hzero : ∀ q' : K, q' ≠ 0 → ‖q'‖ < ε → HasSum (fun N => (A N - Bc N) * q' ^ N) 0)
    {B₀ : ℝ} (hB₀le : ∀ N, ‖(A N - Bc N) * q₀ ^ N‖ ≤ B₀)
    (N : ℕ) (hlow : ∀ j, j < N → A j - Bc j = 0) :
    A N - Bc N = 0 := by
  have hB₀0 : 0 ≤ B₀ := le_trans (norm_nonneg _) (hB₀le 0)
  have hq₀norm : (0 : ℝ) < ‖q₀‖ := norm_pos_iff.mpr hq₀0

  have hkey : ∀ s : ℕ, ‖A N - Bc N‖ ≤ B₀ * ‖q₀‖ ^ s := by
    intro s
    set t : ℕ := s + N with ht
    set q' : K := q₀ ^ (t + 1) with hq'
    have hq'0 : q' ≠ 0 := pow_ne_zero _ hq₀0
    have hq'norm : ‖q'‖ = ‖q₀‖ ^ (t + 1) := by rw [hq', norm_pow]
    have hq'ε : ‖q'‖ < ε := by
      rw [hq'norm]
      have h1 : ‖q₀‖ ^ (t + 1) ≤ ‖q₀‖ := by
        calc ‖q₀‖ ^ (t + 1) = ‖q₀‖ ^ t * ‖q₀‖ := by rw [pow_succ]
          _ ≤ 1 * ‖q₀‖ := by
              have h2 : ‖q₀‖ ^ t ≤ 1 := pow_le_one₀ (norm_nonneg _) (le_of_lt hq₀1)
              exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
          _ = ‖q₀‖ := one_mul _
      exact lt_of_le_of_lt h1 hq₀ε
    have hH := hzero q' hq'0 hq'ε
    have hsum := hH.summable
    have htsum : ∑' m, (A m - Bc m) * q' ^ m = 0 := hH.tsum_eq

    have hhead : ∑ m ∈ Finset.range (N + 1), (A m - Bc m) * q' ^ m
        = (A N - Bc N) * q' ^ N := by
      refine Finset.sum_eq_single_of_mem N (Finset.mem_range.mpr (by omega)) ?_
      intro j hj hjne
      have hjN : j < N := by
        have := Finset.mem_range.mp hj
        omega
      rw [hlow j hjN, zero_mul]
    have hsplit := hsum.sum_add_tsum_nat_add (N + 1)
    rw [hhead, htsum] at hsplit
    have htail : (A N - Bc N) * q' ^ N
        = -∑' m, (A (m + (N + 1)) - Bc (m + (N + 1))) * q' ^ (m + (N + 1)) := by
      linear_combination hsplit

    have hterm : ∀ m : ℕ,
        ‖(A (m + (N + 1)) - Bc (m + (N + 1))) * q' ^ (m + (N + 1))‖
          ≤ B₀ * ‖q₀‖ ^ (t * (N + 1)) := by
      intro m
      have h1 : ‖(A (m + (N + 1)) - Bc (m + (N + 1))) * q' ^ (m + (N + 1))‖
          = ‖(A (m + (N + 1)) - Bc (m + (N + 1))) * q₀ ^ (m + (N + 1))‖
            * ‖q₀‖ ^ (t * (m + (N + 1))) := by
        rw [norm_mul, norm_mul, hq', norm_pow, norm_pow, norm_pow, ← pow_mul, mul_assoc,
          ← pow_add]
        congr 2
        ring
      rw [h1]
      have h2 : ‖q₀‖ ^ (t * (m + (N + 1))) ≤ ‖q₀‖ ^ (t * (N + 1)) := by
        apply pow_le_pow_of_le_one (norm_nonneg _) (le_of_lt hq₀1)
        have h3 : N + 1 ≤ m + (N + 1) := by omega
        exact Nat.mul_le_mul_left t h3
      calc ‖(A (m + (N + 1)) - Bc (m + (N + 1))) * q₀ ^ (m + (N + 1))‖
            * ‖q₀‖ ^ (t * (m + (N + 1)))
          ≤ B₀ * ‖q₀‖ ^ (t * (m + (N + 1))) :=
            mul_le_mul_of_nonneg_right (hB₀le _) (by positivity)
        _ ≤ B₀ * ‖q₀‖ ^ (t * (N + 1)) := mul_le_mul_of_nonneg_left h2 hB₀0
    have htailnorm : ‖(A N - Bc N) * q' ^ N‖ ≤ B₀ * ‖q₀‖ ^ (t * (N + 1)) := by
      rw [htail, norm_neg]
      exact norm_tsum_le_of_forall_le_of_nonneg (by positivity) hterm

    have hq'powpos : (0 : ℝ) < ‖q'‖ ^ N := pow_pos (norm_pos_iff.mpr hq'0) N
    have hexp : t * (N + 1) = s + (t + 1) * N := by
      rw [ht]; ring
    have hfactor : B₀ * ‖q₀‖ ^ (t * (N + 1)) = (B₀ * ‖q₀‖ ^ s) * ‖q'‖ ^ N := by
      rw [hexp, pow_add, hq'norm, ← pow_mul]
      ring
    have hLHS : ‖(A N - Bc N) * q' ^ N‖ = ‖A N - Bc N‖ * ‖q'‖ ^ N := by
      rw [norm_mul, norm_pow]
    rw [hLHS, hfactor] at htailnorm
    exact le_of_mul_le_mul_right htailnorm hq'powpos

  have hlim : Tendsto (fun s : ℕ => B₀ * ‖q₀‖ ^ s) atTop (nhds 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q₀) hq₀1
    have h2 := h1.const_mul B₀
    simpa using h2
  have hnorm0 : ‖A N - Bc N‖ ≤ 0 := ge_of_tendsto' hlim hkey
  have hzero' : ‖A N - Bc N‖ = 0 := le_antisymm hnorm0 (norm_nonneg _)
  exact norm_eq_zero.mp hzero'

theorem coeff_eq_of_hasSum_eq {A Bc : ℕ → K} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ q' : K, q' ≠ 0 → ‖q'‖ < ε → ∃ S : K,
      HasSum (fun N => A N * q' ^ N) S ∧ HasSum (fun N => Bc N * q' ^ N) S) :
    ∀ N, A N = Bc N := by

  have hzero : ∀ q' : K, q' ≠ 0 → ‖q'‖ < ε →
      HasSum (fun N => (A N - Bc N) * q' ^ N) 0 := by
    intro q' h0 hlt
    obtain ⟨S, h1, h2⟩ := h q' h0 hlt
    have h3 := h1.sub h2
    rw [sub_self] at h3
    have hfun : (fun N => (A N - Bc N) * q' ^ N)
        = fun N => A N * q' ^ N - Bc N * q' ^ N := by
      funext N; ring
    rwa [hfun]

  obtain ⟨q₀, hq₀pos, hq₀lt⟩ := NormedField.exists_norm_lt K (lt_min hε one_pos)
  have hq₀0 : q₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hq₀pos
    exact lt_irrefl _ hq₀pos
  have hq₀ε : ‖q₀‖ < ε := lt_of_lt_of_le hq₀lt (min_le_left _ _)
  have hq₀1 : ‖q₀‖ < 1 := lt_of_lt_of_le hq₀lt (min_le_right _ _)

  have hsum₀ : Summable fun N => (A N - Bc N) * q₀ ^ N := (hzero q₀ hq₀0 hq₀ε).summable
  have htend : Tendsto (fun N => ‖(A N - Bc N) * q₀ ^ N‖) atTop (nhds 0) := by
    have h1 := hsum₀.tendsto_atTop_zero
    have h2 := (continuous_norm.tendsto (0 : K)).comp h1
    simpa [Function.comp_def] using h2
  obtain ⟨B₀, hB₀mem⟩ := htend.bddAbove_range
  have hB₀le : ∀ N, ‖(A N - Bc N) * q₀ ^ N‖ ≤ B₀ := fun N => hB₀mem ⟨N, rfl⟩

  suffices hall : ∀ R N : ℕ, N ≤ R → A N - Bc N = 0 by
    intro N
    exact sub_eq_zero.mp (hall N N le_rfl)
  intro R
  induction R with
  | zero =>
      intro N hNR
      have hN0 : N = 0 := by omega
      subst hN0
      exact coeff_sub_eq_zero_of_forall_lt hq₀0 hq₀1 hq₀ε hzero hB₀le 0 (fun j hj => absurd hj (by omega))
  | succ R ihR =>
      intro N hNR
      rcases Nat.lt_or_ge N (R + 1) with hN | hN
      · exact ihR N (by omega)
      · have hNeq : N = R + 1 := by omega
        subst hNeq
        exact coeff_sub_eq_zero_of_forall_lt hq₀0 hq₀1 hq₀ε hzero hB₀le (R + 1)
          (fun j hj => ihR j (by omega))

end Uniqueness

end TateCurve

set_option autoImplicit false

set_option linter.unusedSectionVars false

open scoped NNReal
open IsUltrametricDist Filter Finset

namespace TateCurve
p2m_export "TateCurve" "auxiliaryUnit norm_auxiliaryUnit auxiliaryUnit_ne_one auxiliaryEvalRows symSumNum symProdNum OffLattice OffLattice.zpow_mul OffLattice.inv AddParams AddParams.swap addDefectSum addDefectSum_q_mul_left nodal_symSum offLattice_of_norm_eq_one specTail specAlpha specGamma summable_norm_a₄Series summable_norm_a₆Series summable_norm_xSeries summable_norm_ySeries ne_zero_of_one_lt_norm norm_lt_one_of_norm_mul_norm_lt_one norm_inv_lt_one_of_one_lt_norm tent tateXTerm_mul_Fz_eq_tent cauchyMul cauchyMul_zero cauchyMul_one qSeries_mul summable_norm_cauchyMul xCoeffFull xCoeffFull_zero xCoeffFull_succ yCoeffFull yCoeffFull_zero yCoeffFull_succ a₄Coeff a₄Coeff_zero a₄Coeff_succ a₆Coeff a₆Coeff_zero a₆Coeff_succ tateXTerm yfun pointX pointY term term_zero summable_term coeffSum b a₄ a₆ curve curve_a₁ curve_a₃ xDivTerm yDivTerm xCoeff yCoeff pointX_inv pointX_q_mul pointX_zpow_mul pointPsiTwo addDefectDiff DiffHyp ExpansionRegion addDefectSumCoeff psiCoeffFull addDefectDiffCoeff LatticeRep OnHalfLattice pointX_qExpansion pointY_qExpansion pointY_q_mul pointY_inv pointY_zpow_mul"
p2m_open "TateCurve~tsum_succ_prod_eq_tsum_divisors"

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

section Region

variable {q u v : K}

lemma offLattice_of_norm_annulus (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hlo : ‖q‖ < ‖u‖) (hhi : ‖q‖ * ‖u‖ < 1) (hne : ‖u‖ ≠ 1) : OffLattice q u := by
  intro n hn
  have hq_pos : (0 : ℝ) < ‖q‖ := norm_pos_iff.mpr hq0
  have hu_pos : (0 : ℝ) < ‖u‖ := lt_trans hq_pos hlo
  have hnorm : ‖q‖ ^ n * ‖u‖ = 1 := by
    have h1 := congrArg norm hn
    rwa [norm_mul, norm_zpow, norm_one] at h1
  rcases lt_trichotomy n 0 with hneg | hzero | hpos
  ·
    have h2 : ‖q‖ ^ (-1 : ℤ) ≤ ‖q‖ ^ n :=
      zpow_le_zpow_right_of_le_one₀ hq_pos (le_of_lt hq1) (by omega)
    rw [zpow_neg_one] at h2
    have h3 : ‖q‖⁻¹ * ‖u‖ ≤ ‖q‖ ^ n * ‖u‖ := mul_le_mul_of_nonneg_right h2 (le_of_lt hu_pos)
    rw [hnorm] at h3
    have h4 : ‖u‖ ≤ ‖q‖ := by
      have h5 : ‖q‖ * (‖q‖⁻¹ * ‖u‖) ≤ ‖q‖ * 1 := mul_le_mul_of_nonneg_left h3 (le_of_lt hq_pos)
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hq_pos), one_mul, mul_one] at h5
    linarith
  ·
    rw [hzero, zpow_zero, one_mul] at hnorm
    exact hne hnorm
  ·
    have h2 : ‖q‖ ^ n ≤ ‖q‖ ^ (1 : ℤ) :=
      zpow_le_zpow_right_of_le_one₀ hq_pos (le_of_lt hq1) (by omega)
    rw [zpow_one] at h2
    have h3 : ‖q‖ ^ n * ‖u‖ ≤ ‖q‖ * ‖u‖ := mul_le_mul_of_nonneg_right h2 (le_of_lt hu_pos)
    rw [hnorm] at h3
    linarith

lemma expansionRegion_of_spectator {q' w v : K} (hq'0 : q' ≠ 0)
    (hlo : ‖q'‖ < ‖w‖) (hhi : ‖q'‖ * ‖w‖ < 1) (hwne : ‖w‖ ≠ 1)
    (hv : ‖v‖ = 1) (hv1 : v ≠ 1) : ExpansionRegion q' w v := by
  have hq'pos : (0 : ℝ) < ‖q'‖ := norm_pos_iff.mpr hq'0
  have hwpos : (0 : ℝ) < ‖w‖ := lt_trans hq'pos hlo
  have hw0 : w ≠ 0 := norm_pos_iff.mp hwpos
  have hv0 : v ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hv
    exact zero_ne_one hv
  have hq'1 : ‖q'‖ < 1 := by
    by_cases hge : 1 ≤ ‖q'‖
    · exfalso
      have h2 : ‖w‖ ≤ ‖q'‖ * ‖w‖ := le_mul_of_one_le_left (le_of_lt hwpos) hge
      have h3 : ‖w‖ < 1 := lt_of_le_of_lt h2 hhi
      linarith
    · exact not_le.mp hge
  have hmul_norm : ‖w * v‖ = ‖w‖ := by rw [norm_mul, hv, mul_one]
  have hdiv_norm : ‖w * v⁻¹‖ = ‖w‖ := by rw [norm_mul, norm_inv, hv, inv_one, mul_one]
  have hofflat_w : OffLattice q' w := offLattice_of_norm_annulus hq'0 hq'1 hlo hhi hwne
  have hofflat_v : OffLattice q' v := offLattice_of_norm_eq_one hq'0 hq'1 hv hv1
  have hofflat_mul : OffLattice q' (w * v) := by
    refine offLattice_of_norm_annulus hq'0 hq'1 ?_ ?_ ?_ <;> rw [hmul_norm]
    exacts [hlo, hhi, hwne]
  have hofflat_div : OffLattice q' (w * v⁻¹) := by
    refine offLattice_of_norm_annulus hq'0 hq'1 ?_ ?_ ?_ <;> rw [hdiv_norm]
    exacts [hlo, hhi, hwne]
  refine ⟨⟨hq'0, hw0, hv0, hofflat_w, hofflat_v, hofflat_mul, hofflat_div⟩,
    hq'1, hlo, hhi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv]; exact hq'1
  · rw [hv, mul_one]; exact hq'1
  · rw [hmul_norm]; exact hlo
  · rw [hmul_norm]; exact hhi
  · rw [hdiv_norm]; exact hlo
  · rw [hdiv_norm]; exact hhi

end Region

end TateCurve

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace TateCurve
p2m_export "TateCurve" "auxiliaryUnit norm_auxiliaryUnit auxiliaryUnit_ne_one auxiliaryEvalRows symSumNum symProdNum OffLattice OffLattice.zpow_mul OffLattice.inv AddParams AddParams.swap addDefectSum addDefectSum_q_mul_left nodal_symSum offLattice_of_norm_eq_one specTail specAlpha specGamma summable_norm_a₄Series summable_norm_a₆Series summable_norm_xSeries summable_norm_ySeries ne_zero_of_one_lt_norm norm_lt_one_of_norm_mul_norm_lt_one norm_inv_lt_one_of_one_lt_norm tent tateXTerm_mul_Fz_eq_tent cauchyMul cauchyMul_zero cauchyMul_one qSeries_mul summable_norm_cauchyMul xCoeffFull xCoeffFull_zero xCoeffFull_succ yCoeffFull yCoeffFull_zero yCoeffFull_succ a₄Coeff a₄Coeff_zero a₄Coeff_succ a₆Coeff a₆Coeff_zero a₆Coeff_succ tateXTerm yfun pointX pointY term term_zero summable_term coeffSum b a₄ a₆ curve curve_a₁ curve_a₃ xDivTerm yDivTerm xCoeff yCoeff pointX_inv pointX_q_mul pointX_zpow_mul pointPsiTwo addDefectDiff DiffHyp ExpansionRegion addDefectSumCoeff psiCoeffFull addDefectDiffCoeff LatticeRep OnHalfLattice pointX_qExpansion pointY_qExpansion pointY_q_mul pointY_inv pointY_zpow_mul"
p2m_open "TateCurve~tsum_succ_prod_eq_tsum_divisors"

open scoped NNReal

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {q u v : K}

section Helpers

private lemma nnnorm_lt_one_of_norm_lt_one₂ {x : K} (h : ‖x‖ < 1) : ‖x‖₊ < 1 := by
  exact_mod_cast h

private lemma nnnorm_mul_lt_one_and_nnnorm_mul_inv_lt_one {w : K} (hq0 : q ≠ 0) (hlo : ‖q‖ < ‖w‖)
    (hhi : ‖q‖ * ‖w‖ < 1) : ‖q * w‖₊ < 1 ∧ ‖q * w⁻¹‖₊ < 1 := by
  have hqpos : (0 : ℝ) < ‖q‖ := norm_pos_iff.mpr hq0
  have hwpos : (0 : ℝ) < ‖w‖ := lt_trans hqpos hlo
  constructor
  · have h1 : ‖q * w‖ < 1 := by rw [norm_mul]; exact hhi
    exact nnnorm_lt_one_of_norm_lt_one₂ h1
  · have h2 : ‖q * w⁻¹‖ < 1 := by
      rw [norm_mul, norm_inv, ← div_eq_mul_inv]
      exact (div_lt_one hwpos).mpr hlo
    exact nnnorm_lt_one_of_norm_lt_one₂ h2

private lemma hasSum_qSeries_of_eq_tsum {c : ℕ → K} {x : K}
    (hn : Summable fun N => ‖c N * q ^ N‖) (hx : x = ∑' N : ℕ, c N * q ^ N) :
    HasSum (fun N => c N * q ^ N) x := by
  rw [hx]; exact hn.of_norm.hasSum

private lemma hasSum_qSeries_cauchyMul {c d : ℕ → K} {x y : K}
    (hc : Summable fun N => ‖c N * q ^ N‖) (hd : Summable fun N => ‖d N * q ^ N‖)
    (hx : HasSum (fun N => c N * q ^ N) x) (hy : HasSum (fun N => d N * q ^ N) y) :
    HasSum (fun N => cauchyMul c d N * q ^ N) (x * y) := by
  have hval : x * y = ∑' N : ℕ, cauchyMul c d N * q ^ N := by
    rw [← hx.tsum_eq, ← hy.tsum_eq]
    exact qSeries_mul hc hd
  rw [hval]
  exact ((summable_norm_cauchyMul hc hd).of_norm).hasSum

private lemma hasSum_congr_fun {f g : ℕ → K} {x : K} (h : HasSum f x)
    (heq : ∀ N, g N = f N) : HasSum g x := by
  have hfg : g = f := funext heq
  rw [hfg]; exact h

end Helpers

section Coefficients

variable (u v)
variable {u v}

theorem addDefectSumCoeff_zero (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu1 : u ≠ 1) (hv1 : v ≠ 1)
    (huv : u * v ≠ 1) (huv' : u * v⁻¹ ≠ 1) :
    addDefectSumCoeff u v 0 = 0 := by
  have hnodal := nodal_symSum (K := K) hu0 hv0 hu1 hv1 huv huv'
  simp only [addDefectSumCoeff, cauchyMul_zero, xCoeffFull_zero, a₄Coeff_zero, a₆Coeff_zero]
  linear_combination hnodal

end Coefficients

section Expansion

set_option maxHeartbeats 3200000 in

theorem addDefectSum_qExpansion (hreg : ExpansionRegion q u v) :
    HasSum (fun N : ℕ => addDefectSumCoeff u v N * q ^ N) (addDefectSum q u v) := by

  have hq0 : q ≠ 0 := hreg.params.q_ne_zero
  have hu0 : u ≠ 0 := hreg.params.u_ne_zero
  have hv0 : v ≠ 0 := hreg.params.v_ne_zero
  have hm0 : u * v ≠ 0 := mul_ne_zero hu0 hv0
  have hd0 : u * v⁻¹ ≠ 0 := mul_ne_zero hu0 (inv_ne_zero hv0)
  have hq1 : ‖q‖₊ < 1 := nnnorm_lt_one_of_norm_lt_one₂ hreg.norm_q_lt_one
  obtain ⟨hqu, hqu'⟩ := nnnorm_mul_lt_one_and_nnnorm_mul_inv_lt_one hq0 hreg.u_lo hreg.u_hi
  obtain ⟨hqv, hqv'⟩ := nnnorm_mul_lt_one_and_nnnorm_mul_inv_lt_one hq0 hreg.v_lo hreg.v_hi
  obtain ⟨hqm, hqm'⟩ := nnnorm_mul_lt_one_and_nnnorm_mul_inv_lt_one hq0 hreg.mul_lo hreg.mul_hi
  obtain ⟨hqd, hqd'⟩ := nnnorm_mul_lt_one_and_nnnorm_mul_inv_lt_one hq0 hreg.div_lo hreg.div_hi

  have nP : Summable fun N => ‖xCoeffFull u N * q ^ N‖ := summable_norm_xSeries hq1 hqu hqu'
  have nQ : Summable fun N => ‖xCoeffFull v N * q ^ N‖ := summable_norm_xSeries hq1 hqv hqv'
  have nM : Summable fun N => ‖xCoeffFull (u * v) N * q ^ N‖ :=
    summable_norm_xSeries hq1 hqm hqm'
  have nD : Summable fun N => ‖xCoeffFull (u * v⁻¹) N * q ^ N‖ :=
    summable_norm_xSeries hq1 hqd hqd'
  have nA4 : Summable fun N => ‖a₄Coeff (K := K) N * q ^ N‖ := summable_norm_a₄Series hq1
  have nA6 : Summable fun N => ‖a₆Coeff (K := K) N * q ^ N‖ := summable_norm_a₆Series hq1

  have hXu : HasSum (fun N => xCoeffFull u N * q ^ N) (pointX q u) :=
    hasSum_qSeries_of_eq_tsum nP
      (pointX_eq_tsum hq0 hq1 hu0 hreg.params.offLattice_u hqu hqu')
  have hXv : HasSum (fun N => xCoeffFull v N * q ^ N) (pointX q v) :=
    hasSum_qSeries_of_eq_tsum nQ
      (pointX_eq_tsum hq0 hq1 hv0 hreg.params.offLattice_v hqv hqv')
  have hXm : HasSum (fun N => xCoeffFull (u * v) N * q ^ N) (pointX q (u * v)) :=
    hasSum_qSeries_of_eq_tsum nM
      (pointX_eq_tsum hq0 hq1 hm0 hreg.params.offLattice_mul hqm hqm')
  have hXd : HasSum (fun N => xCoeffFull (u * v⁻¹) N * q ^ N) (pointX q (u * v⁻¹)) :=
    hasSum_qSeries_of_eq_tsum nD
      (pointX_eq_tsum hq0 hq1 hd0 hreg.params.offLattice_div hqd hqd')
  have hA4 : HasSum (fun N => a₄Coeff (K := K) N * q ^ N) (a₄ q) :=
    hasSum_qSeries_of_eq_tsum nA4 (a₄_eq_tsum hq1)
  have hA6 : HasSum (fun N => a₆Coeff (K := K) N * q ^ N) (a₆ q) :=
    hasSum_qSeries_of_eq_tsum nA6 (a₆_eq_tsum hq1)

  have nPP := summable_norm_cauchyMul nP nP
  have nPQ := summable_norm_cauchyMul nP nQ
  have nQQ := summable_norm_cauchyMul nQ nQ
  have hPP := hasSum_qSeries_cauchyMul nP nP hXu hXu
  have hPQ := hasSum_qSeries_cauchyMul nP nQ hXu hXv
  have hQQ := hasSum_qSeries_cauchyMul nQ nQ hXv hXv

  have H1 := hasSum_qSeries_cauchyMul nM nPP hXm hPP
  have H2 := hasSum_qSeries_cauchyMul nM nPQ hXm hPQ
  have H3 := hasSum_qSeries_cauchyMul nM nQQ hXm hQQ
  have H4 := hasSum_qSeries_cauchyMul nD nPP hXd hPP
  have H5 := hasSum_qSeries_cauchyMul nD nPQ hXd hPQ
  have H6 := hasSum_qSeries_cauchyMul nD nQQ hXd hQQ
  have H7 := hasSum_qSeries_cauchyMul nP nPQ hXu hPQ
  have H8 := hasSum_qSeries_cauchyMul nP nQQ hXu hQQ
  have H10 := hasSum_qSeries_cauchyMul nA4 nP hA4 hXu
  have H11 := hasSum_qSeries_cauchyMul nA4 nQ hA4 hXv

  have S1 := H1.sub (H2.mul_left 2)
  have S2 := S1.add H3
  have S3 := S2.add H4
  have S4 := S3.sub (H5.mul_left 2)
  have S5 := S4.add H6
  have S6 := S5.sub (H7.mul_left 2)
  have S7 := S6.sub (H8.mul_left 2)
  have S8 := S7.sub hPQ
  have S9 := S8.sub (H10.mul_left 2)
  have S10 := S9.sub (H11.mul_left 2)
  have Hbig := S10.sub (hA6.mul_left 4)
  have hdefect : addDefectSum q u v
      = pointX q (u * v) * (pointX q u * pointX q u)
        - 2 * (pointX q (u * v) * (pointX q u * pointX q v))
        + pointX q (u * v) * (pointX q v * pointX q v)
        + pointX q (u * v⁻¹) * (pointX q u * pointX q u)
        - 2 * (pointX q (u * v⁻¹) * (pointX q u * pointX q v))
        + pointX q (u * v⁻¹) * (pointX q v * pointX q v)
        - 2 * (pointX q u * (pointX q u * pointX q v))
        - 2 * (pointX q u * (pointX q v * pointX q v))
        - pointX q u * pointX q v
        - 2 * (a₄ q * pointX q u)
        - 2 * (a₄ q * pointX q v)
        - 4 * a₆ q := by
    simp only [addDefectSum, symSumNum]
    ring
  rw [hdefect]
  exact hasSum_congr_fun Hbig fun N => by
    simp only [addDefectSumCoeff]
    ring

end Expansion

section Bridge

theorem rowExpansion_of_coeff_eq {s : ℕ → ℕ → Finset ℤ} {a : ℕ → ℕ → ℤ → K}
    (hrow : ∀ q' u' v' : K, ExpansionRegion q' u' v' → ∀ M : ℕ,
      addDefectSumCoeff u' v' M
        = ∑ k ∈ Finset.Icc 1 M, (∑ j ∈ s M k, a M k j * v' ^ j) * (u' ^ k + u'⁻¹ ^ k - 2)) :
    ∀ q' u' v' : K, ExpansionRegion q' u' v' →
      HasSum (fun M : ℕ =>
        (∑ k ∈ Finset.Icc 1 M,
            (∑ j ∈ s M k, a M k j * v' ^ j) * (u' ^ k + u'⁻¹ ^ k - 2)) * q' ^ M)
        (addDefectSum q' u' v') := by
  intro q' u' v' hreg'
  refine hasSum_congr_fun (addDefectSum_qExpansion hreg') fun M => ?_
  rw [hrow q' u' v' hreg' M]

end Bridge

end TateCurve

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

namespace TateCurve
p2m_export "TateCurve" "auxiliaryUnit norm_auxiliaryUnit auxiliaryUnit_ne_one auxiliaryEvalRows symSumNum symProdNum OffLattice OffLattice.zpow_mul OffLattice.inv AddParams AddParams.swap addDefectSum addDefectSum_q_mul_left nodal_symSum offLattice_of_norm_eq_one specTail specAlpha specGamma summable_norm_a₄Series summable_norm_a₆Series summable_norm_xSeries summable_norm_ySeries ne_zero_of_one_lt_norm norm_lt_one_of_norm_mul_norm_lt_one norm_inv_lt_one_of_one_lt_norm tent tateXTerm_mul_Fz_eq_tent cauchyMul cauchyMul_zero cauchyMul_one qSeries_mul summable_norm_cauchyMul xCoeffFull xCoeffFull_zero xCoeffFull_succ yCoeffFull yCoeffFull_zero yCoeffFull_succ a₄Coeff a₄Coeff_zero a₄Coeff_succ a₆Coeff a₆Coeff_zero a₆Coeff_succ tateXTerm yfun pointX pointY term term_zero summable_term coeffSum b a₄ a₆ curve curve_a₁ curve_a₃ xDivTerm yDivTerm xCoeff yCoeff pointX_inv pointX_q_mul pointX_zpow_mul pointPsiTwo addDefectDiff DiffHyp ExpansionRegion addDefectSumCoeff psiCoeffFull addDefectDiffCoeff LatticeRep OnHalfLattice pointX_qExpansion pointY_qExpansion pointY_q_mul pointY_inv pointY_zpow_mul"
p2m_open "TateCurve~tsum_succ_prod_eq_tsum_divisors"

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {q u v : K}

section NeOne

namespace AddParams p2m_export "TateCurve.AddParams" "swap inv_left inv_right v_ne_zero u_ne_zero offLattice_v q_ne_zero mk offLattice_div offLattice_u offLattice_mul" end AddParams
p2m_open_scoped "TateCurve.AddParams" in

lemma AddParams.div_ne_one (h : AddParams q u v) : u * v⁻¹ ≠ 1 := by
  have h0 := h.offLattice_div 0
  simpa using h0

end NeOne

end TateCurve

set_option autoImplicit false

set_option linter.unusedSectionVars false

open scoped NNReal
open IsUltrametricDist Filter
open WeierstrassCurve.Affine

namespace TateCurve
p2m_export "TateCurve" "auxiliaryUnit norm_auxiliaryUnit auxiliaryUnit_ne_one auxiliaryEvalRows symSumNum symProdNum OffLattice OffLattice.zpow_mul OffLattice.inv AddParams AddParams.swap addDefectSum addDefectSum_q_mul_left nodal_symSum offLattice_of_norm_eq_one specTail specAlpha specGamma summable_norm_a₄Series summable_norm_a₆Series summable_norm_xSeries summable_norm_ySeries ne_zero_of_one_lt_norm norm_lt_one_of_norm_mul_norm_lt_one norm_inv_lt_one_of_one_lt_norm tent tateXTerm_mul_Fz_eq_tent cauchyMul cauchyMul_zero cauchyMul_one qSeries_mul summable_norm_cauchyMul xCoeffFull xCoeffFull_zero xCoeffFull_succ yCoeffFull yCoeffFull_zero yCoeffFull_succ a₄Coeff a₄Coeff_zero a₄Coeff_succ a₆Coeff a₆Coeff_zero a₆Coeff_succ tateXTerm yfun pointX pointY term term_zero summable_term coeffSum b a₄ a₆ curve curve_a₁ curve_a₃ xDivTerm yDivTerm xCoeff yCoeff pointX_inv pointX_q_mul pointX_zpow_mul pointPsiTwo addDefectDiff DiffHyp ExpansionRegion addDefectSumCoeff psiCoeffFull addDefectDiffCoeff LatticeRep OnHalfLattice pointX_qExpansion pointY_qExpansion pointY_q_mul pointY_inv pointY_zpow_mul"
p2m_open "TateCurve~tsum_succ_prod_eq_tsum_divisors"

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

section PsiTwo

variable [CompleteSpace K] {q w : K}
lemma pointPsiTwo_def : pointPsiTwo q w = 2 * pointY q w + pointX q w := rfl

lemma pointPsiTwo_q_mul (hq0 : q ≠ 0) : pointPsiTwo q (q * w) = pointPsiTwo q w := by
  unfold pointPsiTwo
  rw [pointX_q_mul hq0, pointY_q_mul hq0]

lemma sub_negY_curve (q x y : K) : y - (curve q).toAffine.negY x y = 2 * y + x := by
  rw [negY]
  show y - (-y - (curve q).a₁ * x - (curve q).a₃) = 2 * y + x
  rw [curve_a₁, curve_a₃]
  ring

lemma pointPsiTwo_eq_sub_negY :
    pointPsiTwo q w = pointY q w - (curve q).toAffine.negY (pointX q w) (pointY q w) := by
  rw [pointPsiTwo_def, sub_negY_curve]

end PsiTwo

section Defect

variable [CompleteSpace K] {q u v : K}

variable (q u v)
variable {q u v}

lemma addDefectDiff_eq_zero_iff :
    addDefectDiff q u v = 0 ↔
      (pointX q (u * v) - pointX q (u * v⁻¹)) * (pointX q u - pointX q v) ^ 2 =
        -(pointPsiTwo q u * pointPsiTwo q v) := by
  unfold addDefectDiff
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

lemma addDefectDiff_eq_zero_iff' :
    addDefectDiff q u v = 0 ↔
      (pointX q (u * v) - pointX q (u * v⁻¹)) * (pointX q u - pointX q v) ^ 2 =
        -((2 * pointY q u + pointX q u) * (2 * pointY q v + pointX q v)) := by
  unfold addDefectDiff pointPsiTwo
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

lemma addDefectDiff_eq_zero_iff_curve :
    addDefectDiff q u v = 0 ↔
      (pointX q (u * v) - pointX q (u * v⁻¹)) * (pointX q u - pointX q v) ^ 2 =
        -((pointY q u - (curve q).toAffine.negY (pointX q u) (pointY q u)) *
          (pointY q v - (curve q).toAffine.negY (pointX q v) (pointY q v))) := by
  rw [addDefectDiff_eq_zero_iff, pointPsiTwo_eq_sub_negY, pointPsiTwo_eq_sub_negY]

theorem addDefectDiff_q_mul_left (hq0 : q ≠ 0) :
    addDefectDiff q (q * u) v = addDefectDiff q u v := by
  unfold addDefectDiff
  rw [mul_assoc q u v, mul_assoc q u v⁻¹, pointX_q_mul hq0, pointX_q_mul hq0,
    pointX_q_mul hq0, pointPsiTwo_q_mul hq0]

end Defect

section Nodal

variable {u v : K}

theorem nodal_symDiff (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu1 : u ≠ 1) (hv1 : v ≠ 1)
    (huv : u * v ≠ 1) (huv' : u * v⁻¹ ≠ 1) :
    (tateXTerm (u * v) - tateXTerm (u * v⁻¹)) * (tateXTerm u - tateXTerm v) ^ 2 =
      -((2 * yfun u + tateXTerm u) * (2 * yfun v + tateXTerm v)) := by
  have h1u : (1 : K) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
  have h1v : (1 : K) - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv1)
  have h1uv : (1 : K) - u * v ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
  have h1uv' : (1 : K) - u * v⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm huv')
  have hne : u ≠ v := by
    intro h
    exact huv' (by rw [h, mul_inv_cancel₀ hv0])
  have hsub : u - v ≠ 0 := sub_ne_zero.mpr hne
  have hsub' : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  unfold tateXTerm yfun
  field_simp
  ring

end Nodal

end TateCurve

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace TateCurve
p2m_export "TateCurve" "auxiliaryUnit norm_auxiliaryUnit auxiliaryUnit_ne_one auxiliaryEvalRows symSumNum symProdNum OffLattice OffLattice.zpow_mul OffLattice.inv AddParams AddParams.swap addDefectSum addDefectSum_q_mul_left nodal_symSum offLattice_of_norm_eq_one specTail specAlpha specGamma summable_norm_a₄Series summable_norm_a₆Series summable_norm_xSeries summable_norm_ySeries ne_zero_of_one_lt_norm norm_lt_one_of_norm_mul_norm_lt_one norm_inv_lt_one_of_one_lt_norm tent tateXTerm_mul_Fz_eq_tent cauchyMul cauchyMul_zero cauchyMul_one qSeries_mul summable_norm_cauchyMul xCoeffFull xCoeffFull_zero xCoeffFull_succ yCoeffFull yCoeffFull_zero yCoeffFull_succ a₄Coeff a₄Coeff_zero a₄Coeff_succ a₆Coeff a₆Coeff_zero a₆Coeff_succ tateXTerm yfun pointX pointY term term_zero summable_term coeffSum b a₄ a₆ curve curve_a₁ curve_a₃ xDivTerm yDivTerm xCoeff yCoeff pointX_inv pointX_q_mul pointX_zpow_mul pointPsiTwo addDefectDiff DiffHyp ExpansionRegion addDefectSumCoeff psiCoeffFull addDefectDiffCoeff LatticeRep OnHalfLattice pointX_qExpansion pointY_qExpansion pointY_q_mul pointY_inv pointY_zpow_mul"
p2m_open "TateCurve~tsum_succ_prod_eq_tsum_divisors"

open scoped NNReal

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {q u v : K}

section Helpers

private lemma nnnorm_lt_one_of_norm_lt {x : K} (h : ‖x‖ < 1) : ‖x‖₊ < 1 := by
  exact_mod_cast h

private lemma nnnorm_mul_and_mul_inv_lt_one {w : K} (hq0 : q ≠ 0) (hlo : ‖q‖ < ‖w‖)
    (hhi : ‖q‖ * ‖w‖ < 1) : ‖q * w‖₊ < 1 ∧ ‖q * w⁻¹‖₊ < 1 := by
  have hqpos : (0 : ℝ) < ‖q‖ := norm_pos_iff.mpr hq0
  have hwpos : (0 : ℝ) < ‖w‖ := lt_trans hqpos hlo
  constructor
  · have h1 : ‖q * w‖ < 1 := by rw [norm_mul]; exact hhi
    exact nnnorm_lt_one_of_norm_lt h1
  · have h2 : ‖q * w⁻¹‖ < 1 := by
      rw [norm_mul, norm_inv, ← div_eq_mul_inv]
      exact (div_lt_one hwpos).mpr hlo
    exact nnnorm_lt_one_of_norm_lt h2

private lemma hasSum_mul_pow_of_eq_tsum {c : ℕ → K} {x : K}
    (hn : Summable fun N => ‖c N * q ^ N‖) (hx : x = ∑' N : ℕ, c N * q ^ N) :
    HasSum (fun N => c N * q ^ N) x := by
  rw [hx]; exact hn.of_norm.hasSum

private lemma hasSum_cauchyMul_mul_pow {c d : ℕ → K} {x y : K}
    (hc : Summable fun N => ‖c N * q ^ N‖) (hd : Summable fun N => ‖d N * q ^ N‖)
    (hx : HasSum (fun N => c N * q ^ N) x) (hy : HasSum (fun N => d N * q ^ N) y) :
    HasSum (fun N => cauchyMul c d N * q ^ N) (x * y) := by
  have hval : x * y = ∑' N : ℕ, cauchyMul c d N * q ^ N := by
    rw [← hx.tsum_eq, ← hy.tsum_eq]
    exact qSeries_mul hc hd
  rw [hval]
  exact ((summable_norm_cauchyMul hc hd).of_norm).hasSum

private lemma hasSum_of_forall_eq {f g : ℕ → K} {x : K} (h : HasSum f x)
    (heq : ∀ N, g N = f N) : HasSum g x := by
  have hfg : g = f := funext heq
  rw [hfg]; exact h

end Helpers

section PsiCoeff
@[scoped simp] theorem psiCoeffFull_zero : psiCoeffFull u 0 = 2 * yfun u + tateXTerm u := by
  simp [psiCoeffFull]

@[scoped simp] theorem psiCoeffFull_succ (N : ℕ) :
    psiCoeffFull u (N + 1) = 2 * yCoeff u (N + 1) + xCoeff u (N + 1) := by
  simp [psiCoeffFull]

theorem two_yDivTerm_add_xDivTerm (d : ℕ) :
    2 * yDivTerm u d + xDivTerm u d = (d : K) ^ 2 * (u ^ d - u⁻¹ ^ d) := by
  rcases d with _ | k
  · simp [yDivTerm, xDivTerm]
  · have hdvd : 2 ∣ (k + 1) * k := by
      simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd
    have hn : 2 * (k + 1).choose 2 = (k + 1) * k := by
      rw [Nat.choose_two_right, Nat.succ_sub_one, Nat.mul_div_cancel' hdvd]
    have hn2 : 2 * (k + 1).choose 2 + (k + 1) = (k + 1) * (k + 1) := by rw [hn]; ring
    have h2c := congrArg (fun n : ℕ => (n : K)) hn2
    push_cast at h2c
    unfold yDivTerm xDivTerm
    push_cast
    linear_combination (u ^ (k + 1) - u⁻¹ ^ (k + 1)) * h2c

theorem psiCoeffFull_succ_eq_divisorSum (N : ℕ) :
    psiCoeffFull u (N + 1) = ∑ d ∈ (N + 1).divisors, (d : K) ^ 2 * (u ^ d - u⁻¹ ^ d) := by
  rw [psiCoeffFull_succ]
  unfold yCoeff xCoeff
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ => two_yDivTerm_add_xDivTerm d

theorem summable_norm_psiSeries (hq : ‖q‖₊ < 1) (hqu : ‖q * u‖₊ < 1) (hqu' : ‖q * u⁻¹‖₊ < 1) :
    Summable fun N => ‖psiCoeffFull u N * q ^ N‖ := by
  have hY := summable_norm_ySeries (q := q) (u := u) hq hqu hqu'
  have hX := summable_norm_xSeries (q := q) (u := u) hq hqu hqu'
  refine Summable.of_nonneg_of_le (fun N => norm_nonneg _) (fun N => ?_)
    ((hY.mul_left ‖(2 : K)‖).add hX)
  have hsplit : psiCoeffFull u N * q ^ N
      = 2 * (yCoeffFull u N * q ^ N) + xCoeffFull u N * q ^ N := by
    simp only [psiCoeffFull]; ring
  rw [hsplit]
  calc ‖2 * (yCoeffFull u N * q ^ N) + xCoeffFull u N * q ^ N‖
      ≤ ‖2 * (yCoeffFull u N * q ^ N)‖ + ‖xCoeffFull u N * q ^ N‖ := norm_add_le _ _
    _ = ‖(2 : K)‖ * ‖yCoeffFull u N * q ^ N‖ + ‖xCoeffFull u N * q ^ N‖ := by rw [norm_mul]

theorem hasSum_psiSeries (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) (hu0 : u ≠ 0)
    (hu : OffLattice q u) (hqu : ‖q * u‖₊ < 1) (hqu' : ‖q * u⁻¹‖₊ < 1) :
    HasSum (fun N => psiCoeffFull u N * q ^ N) (pointPsiTwo q u) := by
  have nY := summable_norm_ySeries (q := q) (u := u) hq hqu hqu'
  have nX := summable_norm_xSeries (q := q) (u := u) hq hqu hqu'
  have hY : HasSum (fun N => yCoeffFull u N * q ^ N) (pointY q u) :=
    hasSum_mul_pow_of_eq_tsum nY (pointY_eq_tsum hq0 hq hu0 hu hqu hqu')
  have hX : HasSum (fun N => xCoeffFull u N * q ^ N) (pointX q u) :=
    hasSum_mul_pow_of_eq_tsum nX (pointX_eq_tsum hq0 hq hu0 hu hqu hqu')
  have h := (hY.mul_left 2).add hX
  rw [pointPsiTwo_def]
  exact hasSum_of_forall_eq h fun N => by simp only [psiCoeffFull]; ring

end PsiCoeff

section Coefficients

theorem addDefectDiffCoeff_zero (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu1 : u ≠ 1) (hv1 : v ≠ 1)
    (huv : u * v ≠ 1) (huv' : u * v⁻¹ ≠ 1) :
    addDefectDiffCoeff u v 0 = 0 := by
  have hnodal := nodal_symDiff (K := K) hu0 hv0 hu1 hv1 huv huv'
  simp only [addDefectDiffCoeff, cauchyMul_zero, xCoeffFull_zero, psiCoeffFull_zero]
  linear_combination hnodal

end Coefficients

section Expansion

set_option maxHeartbeats 3200000 in

theorem addDefectDiff_qExpansion (hreg : ExpansionRegion q u v) :
    HasSum (fun N : ℕ => addDefectDiffCoeff u v N * q ^ N) (addDefectDiff q u v) := by

  have hq0 : q ≠ 0 := hreg.params.q_ne_zero
  have hu0 : u ≠ 0 := hreg.params.u_ne_zero
  have hv0 : v ≠ 0 := hreg.params.v_ne_zero
  have hm0 : u * v ≠ 0 := mul_ne_zero hu0 hv0
  have hd0 : u * v⁻¹ ≠ 0 := mul_ne_zero hu0 (inv_ne_zero hv0)
  have hq1 : ‖q‖₊ < 1 := nnnorm_lt_one_of_norm_lt hreg.norm_q_lt_one
  obtain ⟨hqu, hqu'⟩ := nnnorm_mul_and_mul_inv_lt_one hq0 hreg.u_lo hreg.u_hi
  obtain ⟨hqv, hqv'⟩ := nnnorm_mul_and_mul_inv_lt_one hq0 hreg.v_lo hreg.v_hi
  obtain ⟨hqm, hqm'⟩ := nnnorm_mul_and_mul_inv_lt_one hq0 hreg.mul_lo hreg.mul_hi
  obtain ⟨hqd, hqd'⟩ := nnnorm_mul_and_mul_inv_lt_one hq0 hreg.div_lo hreg.div_hi

  have nP : Summable fun N => ‖xCoeffFull u N * q ^ N‖ := summable_norm_xSeries hq1 hqu hqu'
  have nQ : Summable fun N => ‖xCoeffFull v N * q ^ N‖ := summable_norm_xSeries hq1 hqv hqv'
  have nM : Summable fun N => ‖xCoeffFull (u * v) N * q ^ N‖ :=
    summable_norm_xSeries hq1 hqm hqm'
  have nD : Summable fun N => ‖xCoeffFull (u * v⁻¹) N * q ^ N‖ :=
    summable_norm_xSeries hq1 hqd hqd'
  have nPsiU : Summable fun N => ‖psiCoeffFull u N * q ^ N‖ :=
    summable_norm_psiSeries hq1 hqu hqu'
  have nPsiV : Summable fun N => ‖psiCoeffFull v N * q ^ N‖ :=
    summable_norm_psiSeries hq1 hqv hqv'

  have hXu : HasSum (fun N => xCoeffFull u N * q ^ N) (pointX q u) :=
    hasSum_mul_pow_of_eq_tsum nP
      (pointX_eq_tsum hq0 hq1 hu0 hreg.params.offLattice_u hqu hqu')
  have hXv : HasSum (fun N => xCoeffFull v N * q ^ N) (pointX q v) :=
    hasSum_mul_pow_of_eq_tsum nQ
      (pointX_eq_tsum hq0 hq1 hv0 hreg.params.offLattice_v hqv hqv')
  have hXm : HasSum (fun N => xCoeffFull (u * v) N * q ^ N) (pointX q (u * v)) :=
    hasSum_mul_pow_of_eq_tsum nM
      (pointX_eq_tsum hq0 hq1 hm0 hreg.params.offLattice_mul hqm hqm')
  have hXd : HasSum (fun N => xCoeffFull (u * v⁻¹) N * q ^ N) (pointX q (u * v⁻¹)) :=
    hasSum_mul_pow_of_eq_tsum nD
      (pointX_eq_tsum hq0 hq1 hd0 hreg.params.offLattice_div hqd hqd')
  have hPsiU : HasSum (fun N => psiCoeffFull u N * q ^ N) (pointPsiTwo q u) :=
    hasSum_psiSeries hq0 hq1 hu0 hreg.params.offLattice_u hqu hqu'
  have hPsiV : HasSum (fun N => psiCoeffFull v N * q ^ N) (pointPsiTwo q v) :=
    hasSum_psiSeries hq0 hq1 hv0 hreg.params.offLattice_v hqv hqv'

  have nPP := summable_norm_cauchyMul nP nP
  have nPQ := summable_norm_cauchyMul nP nQ
  have nQQ := summable_norm_cauchyMul nQ nQ
  have hPP := hasSum_cauchyMul_mul_pow nP nP hXu hXu
  have hPQ := hasSum_cauchyMul_mul_pow nP nQ hXu hXv
  have hQQ := hasSum_cauchyMul_mul_pow nQ nQ hXv hXv

  have H1 := hasSum_cauchyMul_mul_pow nM nPP hXm hPP
  have H2 := hasSum_cauchyMul_mul_pow nM nPQ hXm hPQ
  have H3 := hasSum_cauchyMul_mul_pow nM nQQ hXm hQQ
  have H4 := hasSum_cauchyMul_mul_pow nD nPP hXd hPP
  have H5 := hasSum_cauchyMul_mul_pow nD nPQ hXd hPQ
  have H6 := hasSum_cauchyMul_mul_pow nD nQQ hXd hQQ
  have H7 := hasSum_cauchyMul_mul_pow nPsiU nPsiV hPsiU hPsiV

  have S1 := H1.sub (H2.mul_left 2)
  have S2 := S1.add H3
  have S3 := S2.sub H4
  have S4 := S3.add (H5.mul_left 2)
  have S5 := S4.sub H6
  have Hbig := S5.add H7
  have hdefect : addDefectDiff q u v
      = pointX q (u * v) * (pointX q u * pointX q u)
        - 2 * (pointX q (u * v) * (pointX q u * pointX q v))
        + pointX q (u * v) * (pointX q v * pointX q v)
        - pointX q (u * v⁻¹) * (pointX q u * pointX q u)
        + 2 * (pointX q (u * v⁻¹) * (pointX q u * pointX q v))
        - pointX q (u * v⁻¹) * (pointX q v * pointX q v)
        + pointPsiTwo q u * pointPsiTwo q v := by
    simp only [addDefectDiff]
    ring
  rw [hdefect]
  exact hasSum_of_forall_eq Hbig fun N => by
    simp only [addDefectDiffCoeff]
    ring

end Expansion

section Bridge

theorem diffExpansion_of_coeff_eq {f : K → K → ℕ → K}
    (hcoeff : ∀ q' u' v' : K, ExpansionRegion q' u' v' → ∀ M : ℕ,
      f u' v' M = addDefectDiffCoeff u' v' M) :
    ∀ q' u' v' : K, ExpansionRegion q' u' v' →
      HasSum (fun M : ℕ => f u' v' M * q' ^ M) (addDefectDiff q' u' v') := by
  intro q' u' v' hreg'
  refine hasSum_of_forall_eq (addDefectDiff_qExpansion hreg') fun M => ?_
  rw [hcoeff q' u' v' hreg' M]

end Bridge

end TateCurve
p2m_reactivate "FermatProofs.TateCoefficientUniqueness.TateCurve"

namespace TateCurve
p2m_export "TateCurve" "auxiliaryUnit norm_auxiliaryUnit auxiliaryUnit_ne_one auxiliaryEvalRows symSumNum symProdNum OffLattice OffLattice.zpow_mul OffLattice.inv AddParams AddParams.swap addDefectSum addDefectSum_q_mul_left nodal_symSum offLattice_of_norm_eq_one specTail specAlpha specGamma summable_norm_a₄Series summable_norm_a₆Series summable_norm_xSeries summable_norm_ySeries ne_zero_of_one_lt_norm norm_lt_one_of_norm_mul_norm_lt_one norm_inv_lt_one_of_one_lt_norm tent tateXTerm_mul_Fz_eq_tent cauchyMul cauchyMul_zero cauchyMul_one qSeries_mul summable_norm_cauchyMul xCoeffFull xCoeffFull_zero xCoeffFull_succ yCoeffFull yCoeffFull_zero yCoeffFull_succ a₄Coeff a₄Coeff_zero a₄Coeff_succ a₆Coeff a₆Coeff_zero a₆Coeff_succ tateXTerm yfun pointX pointY term term_zero summable_term coeffSum b a₄ a₆ curve curve_a₁ curve_a₃ xDivTerm yDivTerm xCoeff yCoeff pointX_inv pointX_q_mul pointX_zpow_mul pointPsiTwo addDefectDiff DiffHyp ExpansionRegion addDefectSumCoeff psiCoeffFull addDefectDiffCoeff LatticeRep OnHalfLattice pointX_qExpansion pointY_qExpansion pointY_q_mul pointY_inv pointY_zpow_mul"
p2m_open "TateCurve~tsum_succ_prod_eq_tsum_divisors"
variable {K : Type*} [NontriviallyNormedField K]
section AnnulusTranslateInline
variable {q u : K}
theorem exists_zpow_mul_norm_Ioc (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hu0 : u ≠ 0) :
    ∃ n : ℤ, ‖q‖ < ‖q ^ n * u‖ ∧ ‖q ^ n * u‖ ≤ 1 := by
  have hq_pos : (0 : ℝ) < ‖q‖ := norm_pos_iff.mpr hq0
  have hu_pos : (0 : ℝ) < ‖u‖ := norm_pos_iff.mpr hu0
  have hq_ne : (‖q‖ : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hy : (1 : ℝ) < ‖q‖⁻¹ := one_lt_inv_iff₀.mpr ⟨hq_pos, hq⟩
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hu_pos hy
  have hqk_pos : (0 : ℝ) < ‖q‖ ^ (n + 1 : ℤ) := zpow_pos hq_pos _

  have hcancel : ∀ m : ℤ, ‖q‖⁻¹ ^ m * ‖q‖ ^ m = 1 := fun m => by
    rw [← mul_zpow, inv_mul_cancel₀ hq_ne, one_zpow]
  refine ⟨n + 1, ?_, ?_⟩
  ·
    have hkey : ‖q‖ ^ (n + 1 : ℤ) * ‖q‖⁻¹ ^ n = ‖q‖ := by
      rw [zpow_add₀ hq_ne, zpow_one]
      calc ‖q‖ ^ n * ‖q‖ * ‖q‖⁻¹ ^ n
          = ‖q‖⁻¹ ^ n * (‖q‖ ^ n * ‖q‖) := mul_comm _ _
        _ = ‖q‖⁻¹ ^ n * ‖q‖ ^ n * ‖q‖ := (mul_assoc _ _ _).symm
        _ = 1 * ‖q‖ := by rw [hcancel n]
        _ = ‖q‖ := one_mul _
    have hlt : ‖q‖ ^ (n + 1 : ℤ) * ‖q‖⁻¹ ^ n < ‖q‖ ^ (n + 1 : ℤ) * ‖u‖ :=
      mul_lt_mul_of_pos_left hn1 hqk_pos
    rw [norm_mul, norm_zpow]
    calc ‖q‖ = ‖q‖ ^ (n + 1 : ℤ) * ‖q‖⁻¹ ^ n := hkey.symm
      _ < ‖q‖ ^ (n + 1 : ℤ) * ‖u‖ := hlt
  ·
    have hkey : ‖q‖ ^ (n + 1 : ℤ) * ‖q‖⁻¹ ^ (n + 1) = 1 := by
      calc ‖q‖ ^ (n + 1 : ℤ) * ‖q‖⁻¹ ^ (n + 1)
          = ‖q‖⁻¹ ^ (n + 1) * ‖q‖ ^ (n + 1) := mul_comm _ _
        _ = 1 := hcancel (n + 1)
    have hle : ‖q‖ ^ (n + 1 : ℤ) * ‖u‖ ≤ ‖q‖ ^ (n + 1 : ℤ) * ‖q‖⁻¹ ^ (n + 1) :=
      mul_le_mul_of_nonneg_left hn2 hqk_pos.le
    rw [norm_mul, norm_zpow]
    calc ‖q‖ ^ (n + 1 : ℤ) * ‖u‖ ≤ ‖q‖ ^ (n + 1 : ℤ) * ‖q‖⁻¹ ^ (n + 1) := hle
      _ = 1 := hkey

end AnnulusTranslateInline
p2m_reactivate "FermatProofs.TateCoefficientUniqueness.TateCurve"
end TateCurve
p2m_reactivate "FermatProofs.TateCoefficientUniqueness.TateCurve"

open scoped NNReal

namespace TateCurve
p2m_export "TateCurve" "auxiliaryUnit norm_auxiliaryUnit auxiliaryUnit_ne_one auxiliaryEvalRows symSumNum symProdNum OffLattice OffLattice.zpow_mul OffLattice.inv AddParams AddParams.swap addDefectSum addDefectSum_q_mul_left nodal_symSum offLattice_of_norm_eq_one specTail specAlpha specGamma summable_norm_a₄Series summable_norm_a₆Series summable_norm_xSeries summable_norm_ySeries ne_zero_of_one_lt_norm norm_lt_one_of_norm_mul_norm_lt_one norm_inv_lt_one_of_one_lt_norm tent tateXTerm_mul_Fz_eq_tent cauchyMul cauchyMul_zero cauchyMul_one qSeries_mul summable_norm_cauchyMul xCoeffFull xCoeffFull_zero xCoeffFull_succ yCoeffFull yCoeffFull_zero yCoeffFull_succ a₄Coeff a₄Coeff_zero a₄Coeff_succ a₆Coeff a₆Coeff_zero a₆Coeff_succ tateXTerm yfun pointX pointY term term_zero summable_term coeffSum b a₄ a₆ curve curve_a₁ curve_a₃ xDivTerm yDivTerm xCoeff yCoeff pointX_inv pointX_q_mul pointX_zpow_mul pointPsiTwo addDefectDiff DiffHyp ExpansionRegion addDefectSumCoeff psiCoeffFull addDefectDiffCoeff LatticeRep OnHalfLattice pointX_qExpansion pointY_qExpansion pointY_q_mul pointY_inv pointY_zpow_mul"
p2m_open "TateCurve~tsum_succ_prod_eq_tsum_divisors"

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {q u v w : K}

lemma not_onHalfLattice_of_norm_eq_one (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hw : ‖w‖ = 1) :
    ¬ OnHalfLattice q w := by
  rintro ⟨m, hm⟩
  have ht0 : (0 : ℝ) < ‖q‖ := norm_pos_iff.mpr hq0
  have hqm : ‖(q : K) ^ m * w‖ = ‖q‖ ^ m := by
    rw [norm_mul, norm_zpow, hw, mul_one]
  rw [hqm, ← zpow_add₀ (ne_of_gt ht0)] at hm

  by_cases hm0 : m ≤ 0
  · have h2 : ‖q‖ ^ (0 : ℤ) ≤ ‖q‖ ^ (m + m) :=
      zpow_le_zpow_right_of_le_one₀ ht0 hq.le (by omega)
    rw [zpow_zero, hm] at h2
    linarith
  · have h2 : ‖q‖ ^ (m + m) ≤ ‖q‖ ^ (2 : ℤ) :=
      zpow_le_zpow_right_of_le_one₀ ht0 hq.le (by omega)
    have h3 : ‖q‖ ^ (2 : ℤ) = ‖q‖ * ‖q‖ := by
      rw [show (2 : ℤ) = 1 + 1 by norm_num, zpow_add₀ (ne_of_gt ht0), zpow_one]
    have h4 : ‖q‖ * ‖q‖ < ‖q‖ * 1 := mul_lt_mul_of_pos_left hq ht0
    rw [hm, h3] at h2
    rw [mul_one] at h4
    linarith

private lemma zpow_mul_mul_zpow_mul (hq0 : q ≠ 0) (m n : ℤ) (a b : K) :
    (q ^ m * a) * (q ^ n * b) = q ^ (m + n) * (a * b) := by
  rw [zpow_add₀ hq0]; ring

private lemma inv_zpow_mul_eq (hq0 : q ≠ 0) (n : ℤ) (b : K) :
    (q ^ n * b)⁻¹ = q ^ (-n) * b⁻¹ := by
  rw [mul_inv, zpow_neg]

namespace AddParams
p2m_open_scoped "TateCurve.AddParams" in

private lemma _root_.TateCurve.AddParams.latticeRep {u' v' : K} (hp : AddParams q u v)
    (hu' : LatticeRep q u u') (hv' : LatticeRep q v v') : AddParams q u' v' := by
  have hq0 : q ≠ 0 := hp.q_ne_zero
  obtain ⟨m, hm⟩ := hu'
  obtain ⟨n, hn⟩ := hv'
  have hmulinv : u⁻¹ * v = (u * v⁻¹)⁻¹ := by rw [mul_inv, inv_inv]
  have hdivinv : u⁻¹ * v⁻¹ = (u * v)⁻¹ := (mul_inv u v).symm
  rcases hm with hm | hm <;> rcases hn with hn | hn <;> subst hm <;> subst hn
  · exact
      { q_ne_zero := hq0
        u_ne_zero := mul_ne_zero (zpow_ne_zero m hq0) hp.u_ne_zero
        v_ne_zero := mul_ne_zero (zpow_ne_zero n hq0) hp.v_ne_zero
        offLattice_u := OffLattice.zpow_mul hq0 m hp.offLattice_u
        offLattice_v := OffLattice.zpow_mul hq0 n hp.offLattice_v
        offLattice_mul := by
          rw [zpow_mul_mul_zpow_mul hq0]
          exact OffLattice.zpow_mul hq0 (m + n) hp.offLattice_mul
        offLattice_div := by
          rw [inv_zpow_mul_eq hq0, zpow_mul_mul_zpow_mul hq0]
          exact OffLattice.zpow_mul hq0 (m + -n) hp.offLattice_div }
  · exact
      { q_ne_zero := hq0
        u_ne_zero := mul_ne_zero (zpow_ne_zero m hq0) hp.u_ne_zero
        v_ne_zero := mul_ne_zero (zpow_ne_zero n hq0) (inv_ne_zero hp.v_ne_zero)
        offLattice_u := OffLattice.zpow_mul hq0 m hp.offLattice_u
        offLattice_v := OffLattice.zpow_mul hq0 n (OffLattice.inv hq0 hp.offLattice_v)
        offLattice_mul := by
          rw [zpow_mul_mul_zpow_mul hq0]
          exact OffLattice.zpow_mul hq0 (m + n) hp.offLattice_div
        offLattice_div := by
          rw [inv_zpow_mul_eq hq0, zpow_mul_mul_zpow_mul hq0, inv_inv]
          exact OffLattice.zpow_mul hq0 (m + -n) hp.offLattice_mul }
  · exact
      { q_ne_zero := hq0
        u_ne_zero := mul_ne_zero (zpow_ne_zero m hq0) (inv_ne_zero hp.u_ne_zero)
        v_ne_zero := mul_ne_zero (zpow_ne_zero n hq0) hp.v_ne_zero
        offLattice_u := OffLattice.zpow_mul hq0 m (OffLattice.inv hq0 hp.offLattice_u)
        offLattice_v := OffLattice.zpow_mul hq0 n hp.offLattice_v
        offLattice_mul := by
          rw [zpow_mul_mul_zpow_mul hq0, hmulinv]
          exact OffLattice.zpow_mul hq0 (m + n) (OffLattice.inv hq0 hp.offLattice_div)
        offLattice_div := by
          rw [inv_zpow_mul_eq hq0, zpow_mul_mul_zpow_mul hq0, hdivinv]
          exact OffLattice.zpow_mul hq0 (m + -n) (OffLattice.inv hq0 hp.offLattice_mul) }
  · exact
      { q_ne_zero := hq0
        u_ne_zero := mul_ne_zero (zpow_ne_zero m hq0) (inv_ne_zero hp.u_ne_zero)
        v_ne_zero := mul_ne_zero (zpow_ne_zero n hq0) (inv_ne_zero hp.v_ne_zero)
        offLattice_u := OffLattice.zpow_mul hq0 m (OffLattice.inv hq0 hp.offLattice_u)
        offLattice_v := OffLattice.zpow_mul hq0 n (OffLattice.inv hq0 hp.offLattice_v)
        offLattice_mul := by
          rw [zpow_mul_mul_zpow_mul hq0, hdivinv]
          exact OffLattice.zpow_mul hq0 (m + n) (OffLattice.inv hq0 hp.offLattice_mul)
        offLattice_div := by
          rw [inv_zpow_mul_eq hq0, zpow_mul_mul_zpow_mul hq0, inv_inv, hmulinv]
          exact OffLattice.zpow_mul hq0 (m + -n) (OffLattice.inv hq0 hp.offLattice_div) }

end AddParams
p2m_export "TateCurve" "AddParams.latticeRep"

private lemma pointX_pointY_transport (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) (hp : AddParams q u v)
    {u' v' : K} (hu' : LatticeRep q u u') (hv' : LatticeRep q v v') :
    pointX q u' = pointX q u ∧ pointX q v' = pointX q v ∧
      ((pointX q (u' * v') = pointX q (u * v) ∧
          pointX q (u' * v'⁻¹) = pointX q (u * v⁻¹) ∧
          (2 * pointY q u' + pointX q u') * (2 * pointY q v' + pointX q v') =
            (2 * pointY q u + pointX q u) * (2 * pointY q v + pointX q v)) ∨
        (pointX q (u' * v') = pointX q (u * v⁻¹) ∧
          pointX q (u' * v'⁻¹) = pointX q (u * v) ∧
          (2 * pointY q u' + pointX q u') * (2 * pointY q v' + pointX q v') =
            -((2 * pointY q u + pointX q u) * (2 * pointY q v + pointX q v)))) := by
  have hu0 : u ≠ 0 := hp.u_ne_zero
  have hv0 : v ≠ 0 := hp.v_ne_zero
  have hmul0 : u * v ≠ 0 := mul_ne_zero hu0 hv0
  have hdiv0 : u * v⁻¹ ≠ 0 := mul_ne_zero hu0 (inv_ne_zero hv0)
  have hmulinv : u⁻¹ * v = (u * v⁻¹)⁻¹ := by rw [mul_inv, inv_inv]
  have hdivinv : u⁻¹ * v⁻¹ = (u * v)⁻¹ := (mul_inv u v).symm
  obtain ⟨m, hm⟩ := hu'
  obtain ⟨n, hn⟩ := hv'
  rcases hm with hm | hm <;> rcases hn with hn | hn <;> subst hm <;> subst hn
  ·
    have hXu : pointX q (q ^ m * u) = pointX q u := pointX_zpow_mul hq0 m
    have hXv : pointX q (q ^ n * v) = pointX q v := pointX_zpow_mul hq0 n
    have hXmul : pointX q ((q ^ m * u) * (q ^ n * v)) = pointX q (u * v) := by
      rw [zpow_mul_mul_zpow_mul hq0]; exact pointX_zpow_mul hq0 (m + n)
    have hXdiv : pointX q ((q ^ m * u) * (q ^ n * v)⁻¹) = pointX q (u * v⁻¹) := by
      rw [inv_zpow_mul_eq hq0, zpow_mul_mul_zpow_mul hq0]; exact pointX_zpow_mul hq0 (m + -n)
    have hpsiu : 2 * pointY q (q ^ m * u) + pointX q (q ^ m * u) =
        2 * pointY q u + pointX q u := by
      rw [pointX_zpow_mul hq0, pointY_zpow_mul hq0]
    have hpsiv : 2 * pointY q (q ^ n * v) + pointX q (q ^ n * v) =
        2 * pointY q v + pointX q v := by
      rw [pointX_zpow_mul hq0, pointY_zpow_mul hq0]
    exact ⟨hXu, hXv, Or.inl ⟨hXmul, hXdiv, by rw [hpsiu, hpsiv]⟩⟩
  ·
    have hXu : pointX q (q ^ m * u) = pointX q u := pointX_zpow_mul hq0 m
    have hXv : pointX q (q ^ n * v⁻¹) = pointX q v := by
      rw [pointX_zpow_mul hq0, pointX_inv hq0 hv0 hp.offLattice_v]
    have hXmul : pointX q ((q ^ m * u) * (q ^ n * v⁻¹)) = pointX q (u * v⁻¹) := by
      rw [zpow_mul_mul_zpow_mul hq0]; exact pointX_zpow_mul hq0 (m + n)
    have hXdiv : pointX q ((q ^ m * u) * (q ^ n * v⁻¹)⁻¹) = pointX q (u * v) := by
      rw [inv_zpow_mul_eq hq0, zpow_mul_mul_zpow_mul hq0, inv_inv]; exact pointX_zpow_mul hq0 (m + -n)
    have hpsiu : 2 * pointY q (q ^ m * u) + pointX q (q ^ m * u) =
        2 * pointY q u + pointX q u := by
      rw [pointX_zpow_mul hq0, pointY_zpow_mul hq0]
    have hpsiv : 2 * pointY q (q ^ n * v⁻¹) + pointX q (q ^ n * v⁻¹) =
        -(2 * pointY q v + pointX q v) := by
      rw [pointX_zpow_mul hq0, pointY_zpow_mul hq0,
        pointX_inv hq0 hv0 hp.offLattice_v, pointY_inv hq0 hq hv0 hp.offLattice_v]
      ring
    refine ⟨hXu, hXv, Or.inr ⟨hXmul, hXdiv, ?_⟩⟩
    rw [hpsiu, hpsiv]; ring
  ·
    have hXu : pointX q (q ^ m * u⁻¹) = pointX q u := by
      rw [pointX_zpow_mul hq0, pointX_inv hq0 hu0 hp.offLattice_u]
    have hXv : pointX q (q ^ n * v) = pointX q v := pointX_zpow_mul hq0 n
    have hXmul : pointX q ((q ^ m * u⁻¹) * (q ^ n * v)) = pointX q (u * v⁻¹) := by
      rw [zpow_mul_mul_zpow_mul hq0, hmulinv, pointX_zpow_mul hq0,
        pointX_inv hq0 hdiv0 hp.offLattice_div]
    have hXdiv : pointX q ((q ^ m * u⁻¹) * (q ^ n * v)⁻¹) = pointX q (u * v) := by
      rw [inv_zpow_mul_eq hq0, zpow_mul_mul_zpow_mul hq0, hdivinv, pointX_zpow_mul hq0,
        pointX_inv hq0 hmul0 hp.offLattice_mul]
    have hpsiu : 2 * pointY q (q ^ m * u⁻¹) + pointX q (q ^ m * u⁻¹) =
        -(2 * pointY q u + pointX q u) := by
      rw [pointX_zpow_mul hq0, pointY_zpow_mul hq0,
        pointX_inv hq0 hu0 hp.offLattice_u, pointY_inv hq0 hq hu0 hp.offLattice_u]
      ring
    have hpsiv : 2 * pointY q (q ^ n * v) + pointX q (q ^ n * v) =
        2 * pointY q v + pointX q v := by
      rw [pointX_zpow_mul hq0, pointY_zpow_mul hq0]
    refine ⟨hXu, hXv, Or.inr ⟨hXmul, hXdiv, ?_⟩⟩
    rw [hpsiu, hpsiv]; ring
  ·
    have hXu : pointX q (q ^ m * u⁻¹) = pointX q u := by
      rw [pointX_zpow_mul hq0, pointX_inv hq0 hu0 hp.offLattice_u]
    have hXv : pointX q (q ^ n * v⁻¹) = pointX q v := by
      rw [pointX_zpow_mul hq0, pointX_inv hq0 hv0 hp.offLattice_v]
    have hXmul : pointX q ((q ^ m * u⁻¹) * (q ^ n * v⁻¹)) = pointX q (u * v) := by
      rw [zpow_mul_mul_zpow_mul hq0, hdivinv, pointX_zpow_mul hq0,
        pointX_inv hq0 hmul0 hp.offLattice_mul]
    have hXdiv : pointX q ((q ^ m * u⁻¹) * (q ^ n * v⁻¹)⁻¹) = pointX q (u * v⁻¹) := by
      rw [inv_zpow_mul_eq hq0, zpow_mul_mul_zpow_mul hq0, inv_inv, hmulinv, pointX_zpow_mul hq0,
        pointX_inv hq0 hdiv0 hp.offLattice_div]
    have hpsiu : 2 * pointY q (q ^ m * u⁻¹) + pointX q (q ^ m * u⁻¹) =
        -(2 * pointY q u + pointX q u) := by
      rw [pointX_zpow_mul hq0, pointY_zpow_mul hq0,
        pointX_inv hq0 hu0 hp.offLattice_u, pointY_inv hq0 hq hu0 hp.offLattice_u]
      ring
    have hpsiv : 2 * pointY q (q ^ n * v⁻¹) + pointX q (q ^ n * v⁻¹) =
        -(2 * pointY q v + pointX q v) := by
      rw [pointX_zpow_mul hq0, pointY_zpow_mul hq0,
        pointX_inv hq0 hv0 hp.offLattice_v, pointY_inv hq0 hq hv0 hp.offLattice_v]
      ring
    refine ⟨hXu, hXv, Or.inl ⟨hXmul, hXdiv, ?_⟩⟩
    rw [hpsiu, hpsiv]; ring

theorem symAdd_sum_of_region_latticeRep (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hreg : ∀ u' v' : K, ExpansionRegion q u' v' →
      (pointX q (u' * v') + pointX q (u' * v'⁻¹)) * (pointX q u' - pointX q v') ^ 2 =
        symSumNum q (pointX q u') (pointX q v'))
    (hp : AddParams q u v)
    (hrep : ∃ u' v' : K, LatticeRep q u u' ∧ LatticeRep q v v' ∧ ExpansionRegion q u' v') :
    (pointX q (u * v) + pointX q (u * v⁻¹)) * (pointX q u - pointX q v) ^ 2 =
      symSumNum q (pointX q u) (pointX q v) := by
  obtain ⟨u', v', hu', hv', hR⟩ := hrep
  have hq' : ‖q‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]; exact hq
  obtain ⟨hXu, hXv, hcase⟩ := pointX_pointY_transport hq0 hq' hp hu' hv'
  have hS1 := hreg u' v' hR
  rcases hcase with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h1, h2, hXu, hXv] at hS1 <;>
    linear_combination hS1

theorem diff_identity_of_region_latticeRep (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hreg : ∀ u' v' : K, ExpansionRegion q u' v' →
      (pointX q (u' * v') - pointX q (u' * v'⁻¹)) * (pointX q u' - pointX q v') ^ 2 =
        -((2 * pointY q u' + pointX q u') * (2 * pointY q v' + pointX q v')))
    (hp : AddParams q u v)
    (hrep : ∃ u' v' : K, LatticeRep q u u' ∧ LatticeRep q v v' ∧ ExpansionRegion q u' v') :
    (pointX q (u * v) - pointX q (u * v⁻¹)) * (pointX q u - pointX q v) ^ 2 =
      -((2 * pointY q u + pointX q u) * (2 * pointY q v + pointX q v)) := by
  obtain ⟨u', v', hu', hv', hR⟩ := hrep
  have hq' : ‖q‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]; exact hq
  obtain ⟨hXu, hXv, hcase⟩ := pointX_pointY_transport hq0 hq' hp hu' hv'
  have hD1 := hreg u' v' hR
  rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h3, h1, h2, hXu, hXv] at hD1
  · linear_combination hD1
  · linear_combination -hD1

lemma exists_latticeRep_norm (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hw0 : w ≠ 0) :
    ∃ w' : K, LatticeRep q w w' ∧ ‖q‖ ≤ ‖w'‖ * ‖w'‖ ∧ ‖w'‖ ≤ 1 ∧
      (‖w'‖ * ‖w'‖ = ‖q‖ → OnHalfLattice q w) := by
  obtain ⟨m, hm1, hm2⟩ := exists_zpow_mul_norm_Ioc hq0 hq hw0
  have ht0 : (0 : ℝ) < ‖q‖ := norm_pos_iff.mpr hq0
  have hA0 : (0 : ℝ) < ‖q ^ m * w‖ := lt_trans ht0 hm1
  by_cases hcase : ‖q‖ ≤ ‖q ^ m * w‖ * ‖q ^ m * w‖
  · exact ⟨q ^ m * w, ⟨m, Or.inl rfl⟩, hcase, hm2, fun heq => ⟨m, heq⟩⟩
  · push Not at hcase
    have hB : ‖(q : K) ^ (1 - m) * w⁻¹‖ = ‖q‖ / ‖q ^ m * w‖ := by
      rw [norm_mul, norm_inv, norm_zpow, norm_mul, norm_zpow,
        zpow_sub₀ (ne_of_gt ht0), zpow_one, ← div_eq_mul_inv, div_div]
    have hA2 : (0 : ℝ) < ‖q ^ m * w‖ * ‖q ^ m * w‖ := mul_pos hA0 hA0
    refine ⟨q ^ (1 - m) * w⁻¹, ⟨1 - m, Or.inr rfl⟩, ?_, ?_, ?_⟩
    ·
      rw [hB, div_mul_div_comm, le_div_iff₀ hA2]
      exact mul_le_mul_of_nonneg_left hcase.le ht0.le
    ·
      rw [hB, div_le_one hA0]
      exact hm1.le
    ·
      intro heq
      exfalso
      rw [hB, div_mul_div_comm, div_eq_iff (ne_of_gt hA2)] at heq
      have h1 : ‖q‖ * (‖q ^ m * w‖ * ‖q ^ m * w‖) < ‖q‖ * ‖q‖ :=
        mul_lt_mul_of_pos_left hcase ht0
      linarith

lemma exists_expansionRegion_latticeRep (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hp : AddParams q u v)
    (hloc : ¬ (OnHalfLattice q u ∧ OnHalfLattice q v)) :
    ∃ u' v' : K, LatticeRep q u u' ∧ LatticeRep q v v' ∧ ExpansionRegion q u' v' := by
  obtain ⟨u', hu', hu'sq, hu'le, hu'det⟩ := exists_latticeRep_norm hq0 hq hp.u_ne_zero
  obtain ⟨v', hv', hv'sq, hv'le, hv'det⟩ := exists_latticeRep_norm hq0 hq hp.v_ne_zero
  have hP : AddParams q u' v' := hp.latticeRep hu' hv'
  have ht0 : (0 : ℝ) < ‖q‖ := norm_pos_iff.mpr hq0
  have hu'pos : (0 : ℝ) < ‖u'‖ := norm_pos_iff.mpr hP.u_ne_zero
  have hv'pos : (0 : ℝ) < ‖v'‖ := norm_pos_iff.mpr hP.v_ne_zero

  have hu'lo : ‖q‖ < ‖u'‖ := by
    by_contra hle
    push Not at hle
    have h1 : ‖u'‖ * ‖u'‖ ≤ ‖q‖ * ‖q‖ := mul_le_mul hle hle (norm_nonneg _) ht0.le
    have h2 : ‖q‖ * 1 ≤ ‖q‖ * ‖q‖ := by rw [mul_one]; exact le_trans hu'sq h1
    have h3 : (1 : ℝ) ≤ ‖q‖ := le_of_mul_le_mul_left h2 ht0
    linarith
  have hv'lo : ‖q‖ < ‖v'‖ := by
    by_contra hle
    push Not at hle
    have h1 : ‖v'‖ * ‖v'‖ ≤ ‖q‖ * ‖q‖ := mul_le_mul hle hle (norm_nonneg _) ht0.le
    have h2 : ‖q‖ * 1 ≤ ‖q‖ * ‖q‖ := by rw [mul_one]; exact le_trans hv'sq h1
    have h3 : (1 : ℝ) ≤ ‖q‖ := le_of_mul_le_mul_left h2 ht0
    linarith

  have hprod : ‖q‖ < ‖u'‖ * ‖v'‖ := by
    by_contra hcon
    push Not at hcon
    have e1 : (‖u'‖ * ‖v'‖) * (‖u'‖ * ‖v'‖) ≤ ‖q‖ * ‖q‖ :=
      mul_le_mul hcon hcon (by positivity) ht0.le
    rcases not_and_or.mp hloc with h | h
    · have hu'strict : ‖q‖ < ‖u'‖ * ‖u'‖ :=
        lt_of_le_of_ne hu'sq (fun heq => h (hu'det heq.symm))
      have e2 : ‖q‖ * ‖q‖ ≤ (‖v'‖ * ‖v'‖) * ‖q‖ := mul_le_mul_of_nonneg_right hv'sq ht0.le
      have e3 : (‖v'‖ * ‖v'‖) * ‖q‖ < (‖v'‖ * ‖v'‖) * (‖u'‖ * ‖u'‖) :=
        mul_lt_mul_of_pos_left hu'strict (by positivity)
      nlinarith [e1, e2, e3]
    · have hv'strict : ‖q‖ < ‖v'‖ * ‖v'‖ :=
        lt_of_le_of_ne hv'sq (fun heq => h (hv'det heq.symm))
      have e2 : ‖q‖ * ‖q‖ ≤ (‖u'‖ * ‖u'‖) * ‖q‖ := mul_le_mul_of_nonneg_right hu'sq ht0.le
      have e3 : (‖u'‖ * ‖u'‖) * ‖q‖ < (‖u'‖ * ‖u'‖) * (‖v'‖ * ‖v'‖) :=
        mul_lt_mul_of_pos_left hv'strict (by positivity)
      nlinarith [e1, e2, e3]
  have hqu1 : ‖q‖ * ‖u'‖ ≤ ‖q‖ := by
    have := mul_le_mul_of_nonneg_left hu'le ht0.le
    rwa [mul_one] at this
  have hqv1 : ‖q‖ * ‖v'‖ ≤ ‖q‖ := by
    have := mul_le_mul_of_nonneg_left hv'le ht0.le
    rwa [mul_one] at this
  refine ⟨u', v', hu', hv', ⟨hP, hq, hu'lo, ?_, hv'lo, ?_, ?_, ?_, ?_, ?_⟩⟩
  · linarith
  · linarith
  · rw [norm_mul]; exact hprod
  · rw [norm_mul]
    have h1 : ‖u'‖ * ‖v'‖ ≤ 1 * 1 := mul_le_mul hu'le hv'le (norm_nonneg _) zero_le_one
    rw [mul_one] at h1
    have h2 : ‖q‖ * (‖u'‖ * ‖v'‖) ≤ ‖q‖ * 1 := mul_le_mul_of_nonneg_left h1 ht0.le
    rw [mul_one] at h2
    linarith
  · rw [norm_mul, norm_inv, ← div_eq_mul_inv, lt_div_iff₀ hv'pos]
    linarith
  · rw [norm_mul, norm_inv, ← div_eq_mul_inv, ← mul_div_assoc, div_lt_one hv'pos]
    linarith

theorem symAdd_sum_of_region_of_not_halfLattice (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hreg : ∀ u' v' : K, ExpansionRegion q u' v' →
      (pointX q (u' * v') + pointX q (u' * v'⁻¹)) * (pointX q u' - pointX q v') ^ 2 =
        symSumNum q (pointX q u') (pointX q v'))
    (hp : AddParams q u v) (hloc : ¬ (OnHalfLattice q u ∧ OnHalfLattice q v)) :
    (pointX q (u * v) + pointX q (u * v⁻¹)) * (pointX q u - pointX q v) ^ 2 =
      symSumNum q (pointX q u) (pointX q v) :=
  symAdd_sum_of_region_latticeRep hq0 hq hreg hp
    (exists_expansionRegion_latticeRep hq0 hq hp hloc)

theorem diff_identity_of_region_of_not_halfLattice (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hreg : ∀ u' v' : K, ExpansionRegion q u' v' →
      (pointX q (u' * v') - pointX q (u' * v'⁻¹)) * (pointX q u' - pointX q v') ^ 2 =
        -((2 * pointY q u' + pointX q u') * (2 * pointY q v' + pointX q v')))
    (hp : AddParams q u v) (hloc : ¬ (OnHalfLattice q u ∧ OnHalfLattice q v)) :
    (pointX q (u * v) - pointX q (u * v⁻¹)) * (pointX q u - pointX q v) ^ 2 =
      -((2 * pointY q u + pointX q u) * (2 * pointY q v + pointX q v)) :=
  diff_identity_of_region_latticeRep hq0 hq hreg hp
    (exists_expansionRegion_latticeRep hq0 hq hp hloc)

end TateCurve
p2m_reactivate "FermatProofs.TateCoefficientUniqueness.TateCurve"

p2m_open "TateCurve~tsum_succ_prod_eq_tsum_divisors" in open _root_.FermatProofs.TateCoefficientUniqueness.TateCurve in
open scoped NNReal in
theorem solution :

    (∀ {K : Type u_1} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {u : K},
      psiCoeffFull u 0 = 2 * yfun u + tateXTerm u) ∧

    (∀ {K : Type u_1} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {u : K} (N : ℕ),
      psiCoeffFull u (N + 1) = ∑ d ∈ (N + 1).divisors, (d : K) ^ 2 * (u ^ d - u⁻¹ ^ d)) ∧

    (∀ {K : Type u_1} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {A Bc : ℕ → K} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ q' : K, q' ≠ 0 → ‖q'‖ < ε → ∃ S : K,
      HasSum (fun N => A N * q' ^ N) S ∧ HasSum (fun N => Bc N * q' ^ N) S),
      ∀ N, A N = Bc N) ∧

    (∀ {K : Type u_1} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {q u v : K} (hq0 : q ≠ 0),
      addDefectDiff q (q * u) v = addDefectDiff q u v) ∧

    (∀ {K : Type u_1} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {q' w v : K} (hq'0 : q' ≠ 0)
    (hlo : ‖q'‖ < ‖w‖) (hhi : ‖q'‖ * ‖w‖ < 1) (hwne : ‖w‖ ≠ 1)
    (hv : ‖v‖ = 1) (hv1 : v ≠ 1),
      ExpansionRegion q' w v) ∧

    (∀ {K : Type u_1} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {s : ℕ → ℕ → Finset ℤ} {a : ℕ → ℕ → ℤ → K}
    (hrow : ∀ q' u' v' : K, ExpansionRegion q' u' v' → ∀ M : ℕ,
      addDefectSumCoeff u' v' M
        = ∑ k ∈ Finset.Icc 1 M, (∑ j ∈ s M k, a M k j * v' ^ j) * (u' ^ k + u'⁻¹ ^ k - 2)),
      ∀ q' u' v' : K, ExpansionRegion q' u' v' → HasSum (fun M : ℕ => (∑ k ∈ Finset.Icc 1 M, (∑ j ∈ s M k, a M k j * v' ^ j) * (u' ^ k + u'⁻¹ ^ k - 2)) * q' ^ M) (addDefectSum q' u' v')) ∧

    (∀ {K : Type u_1} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {f : K → K → ℕ → K}
    (hcoeff : ∀ q' u' v' : K, ExpansionRegion q' u' v' → ∀ M : ℕ,
      f u' v' M = addDefectDiffCoeff u' v' M),
      ∀ q' u' v' : K, ExpansionRegion q' u' v' → HasSum (fun M : ℕ => f u' v' M * q' ^ M) (addDefectDiff q' u' v')) ∧

    (∀ {K : Type u_1} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {u v : K} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu1 : u ≠ 1) (hv1 : v ≠ 1)
    (huv : u * v ≠ 1) (huv' : u * v⁻¹ ≠ 1),
      addDefectDiffCoeff u v 0 = 0) ∧

    (∀ {K : Type u_1} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] (q x y : K),
      y - (curve q).toAffine.negY x y = 2 * y + x) ∧

    (∀ {K : Type u_1} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {q u v : K} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hreg : ∀ u' v' : K, ExpansionRegion q u' v' →
      (pointX q (u' * v') + pointX q (u' * v'⁻¹)) * (pointX q u' - pointX q v') ^ 2 =
        symSumNum q (pointX q u') (pointX q v'))
    (hp : AddParams q u v) (hloc : ¬ (OnHalfLattice q u ∧ OnHalfLattice q v)),
      (pointX q (u * v) + pointX q (u * v⁻¹)) * (pointX q u - pointX q v) ^ 2 = symSumNum q (pointX q u) (pointX q v)) ∧

    (∀ {K : Type u_1} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {q u v : K} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hreg : ∀ u' v' : K, ExpansionRegion q u' v' →
      (pointX q (u' * v') - pointX q (u' * v'⁻¹)) * (pointX q u' - pointX q v') ^ 2 =
        -((2 * pointY q u' + pointX q u') * (2 * pointY q v' + pointX q v')))
    (hp : AddParams q u v) (hloc : ¬ (OnHalfLattice q u ∧ OnHalfLattice q v)),
      (pointX q (u * v) - pointX q (u * v⁻¹)) * (pointX q u - pointX q v) ^ 2 = -((2 * pointY q u + pointX q u) * (2 * pointY q v + pointX q v))) ∧

    (∀ {K : Type u_1} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {q w : K} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hw : ‖w‖ = 1),
      ¬ OnHalfLattice q w) ∧

    (∀ {K : Type u_1} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {q u v : K} (hreg : ExpansionRegion q u v),
      HasSum (fun N : ℕ => addDefectSumCoeff u v N * q ^ N) (addDefectSum q u v)) ∧

    (∀ {K : Type u_1} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {u v : K} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu1 : u ≠ 1) (hv1 : v ≠ 1)
    (huv : u * v ≠ 1) (huv' : u * v⁻¹ ≠ 1),
      addDefectSumCoeff u v 0 = 0) ∧

    (∀ {K : Type u_1} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {q u v : K},
      addDefectDiff q u v = 0 ↔ (pointX q (u * v) - pointX q (u * v⁻¹)) * (pointX q u - pointX q v) ^ 2 = -((2 * pointY q u + pointX q u) * (2 * pointY q v + pointX q v))) ∧

    (∀ {K : Type u_1} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {q u v : K},
      addDefectDiff q u v = 0 ↔ (pointX q (u * v) - pointX q (u * v⁻¹)) * (pointX q u - pointX q v) ^ 2 = -((pointY q u - (curve q).toAffine.negY (pointX q u) (pointY q u)) * (pointY q v - (curve q).toAffine.negY (pointX q v) (pointY q v)))) ∧

    (∀ {K : Type u_1} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {q u v : K} {u' v' : K} (hp : AddParams q u v)
    (hu' : LatticeRep q u u') (hv' : LatticeRep q v v'),
      AddParams q u' v') :=
  ⟨TateCurve.psiCoeffFull_zero,
   TateCurve.psiCoeffFull_succ_eq_divisorSum,
   TateCurve.coeff_eq_of_hasSum_eq,
   TateCurve.addDefectDiff_q_mul_left,
   TateCurve.expansionRegion_of_spectator,
   TateCurve.rowExpansion_of_coeff_eq,
   TateCurve.diffExpansion_of_coeff_eq,
   TateCurve.addDefectDiffCoeff_zero,
   TateCurve.sub_negY_curve,
   TateCurve.symAdd_sum_of_region_of_not_halfLattice,
   TateCurve.diff_identity_of_region_of_not_halfLattice,
   TateCurve.not_onHalfLattice_of_norm_eq_one,
   TateCurve.addDefectSum_qExpansion,
   TateCurve.addDefectSumCoeff_zero,
   TateCurve.addDefectDiff_eq_zero_iff',
   TateCurve.addDefectDiff_eq_zero_iff_curve,
   TateCurve.AddParams.latticeRep⟩

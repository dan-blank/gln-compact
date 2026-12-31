import Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import ForMathlib.Compatibility.ShortNames
import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.FamiliesAndTraces
import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
import Functoriality.SmallRank.Assembly.AutomorphicComparison.Assembly
section
open Filter Topology
noncomputable section
namespace RankinSelbergTheory
open SymplecticTransfer (iSym)
theorem x_le {q s : ℝ} (hq : 2 ≤ q) (hs : 1 < s) : q ^ (-s) ≤ 1 / 2 := by
  refine (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : -s ≤ -1)).trans ?_
  rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ two_pos hq
open SymmetricPowerDeduction SymmetricPowerDeduction.AutomorphicData SymmetricPowerDeduction.FamiliesAndTraces in
theorem first {K : TotallyRealSubfield} {c : TotallyRealFieldFinitePlace K → ℕ → ℂ} {w : TotallyRealFieldFinitePlace K → ℂ} (hw : ∀ v, ‖w v‖ ≤ 1) (S : Finset (SymmetricPowerDeduction.Pl K))
    (hc : ∀ v, Sum.inl v ∉ S → (∀ k, ‖c v k‖ ≤ 1) ∧ c v 1 = w v) : ∃ C, ∀ s : ℝ, 1 < s → ∀ L, HasPartialEulerProduct c S s L →
    ∑' v, (w v).re * (qv v : ℝ) ^ (-s) ≤ Real.log ‖L‖ + C := by
  classical
  let U : Finset (TotallyRealFieldFinitePlace K) := S.preimage Sum.inl Sum.inl_injective.injOn
  have sm : ∀ s : ℝ, 1 < s → Summable fun v : TotallyRealFieldFinitePlace K => (qv v : ℝ) ^ (-s) := fun s h =>
    (Equiv.subtypeUnivEquiv (p := fun v : TotallyRealFieldFinitePlace K => Sum.inl v ∉ (∅ : Finset (SymmetricPowerDeduction.Pl K))) (by simp)).symm.summable_iff.2
      ((places_out (K := K) ∅).2.1 s h)
  have s2 := ((places_out S).2.1 2 one_lt_two).mul_left 2
  refine ⟨U.card + ∑' v : Out S, 2 * (qv v.1 : ℝ) ^ (-(2 : ℝ)), ?_⟩
  rintro s h _ ⟨y, hy, rfl⟩
  have xp : ∀ v : TotallyRealFieldFinitePlace K, 0 < (qv v : ℝ) ^ (-s) := fun v => Real.rpow_pos_of_pos (by linarith [two_le_residueCard_real v]) _
  have wr : ∀ v, |(w v).re * (qv v : ℝ) ^ (-s)| ≤ (qv v : ℝ) ^ (-s) := fun v => by
    rw [abs_mul, abs_of_pos (xp v)]
    exact mul_le_of_le_one_left (xp v).le ((Complex.abs_re_le_norm _).trans (hw v))
  have sw : Summable fun v => (w v).re * (qv v : ℝ) ^ (-s) := (sm s h).of_norm_bounded wr
  have e : (fun v : TotallyRealFieldFinitePlace K => v ∈ (↑U : Set (TotallyRealFieldFinitePlace K))ᶜ) = fun v => Sum.inl v ∉ S := by ext v; simp [U]
  have o : ∑' v : ↑(↑U : Set (TotallyRealFieldFinitePlace K))ᶜ, (w v).re * (qv v.1 : ℝ) ^ (-s) = ∑' v : Out S, (w v).re * (qv v.1 : ℝ) ^ (-s) :=
    ((Equiv.subtypeEquivProp e).symm.tsum_eq _).symm
  rw [← sw.sum_add_tsum_compl (s := U), o, Complex.norm_exp, Real.log_exp]
  have a1 : ∑ v ∈ U, (w v).re * (qv v : ℝ) ^ (-s) ≤ U.card := by
    simpa using Finset.sum_le_card_nsmul U _ 1 fun v _ => ((le_abs_self _).trans (wr v)).trans
      ((x_le (two_le_residueCard_real v) h).trans (by norm_num))
  have fb := fun v => (hy.summable.prod_factor v).hasSum
  have a2 := hasSum_le (f := fun v : Out S => (w v).re * (qv v.1 : ℝ) ^ (-s)) (fun v => ?_)
    (sw.subtype _).hasSum ((Complex.hasSum_re (hy.prod_fiberwise fb)).add s2.hasSum)
  · simp only [Function.comp_def] at a2
    linarith
  have q2 := two_le_residueCard_real v.1
  set x := (qv v.1 : ℝ) ^ (-s) with hx
  have x1 : x ≤ 1 / 2 := x_le q2 h
  have x0 := xp v.1
  have nt : ∀ k : ℕ, ‖term c S s (v, k + 1)‖ ≤ x ^ 2 * (1 / 2) ^ k := fun k => by
    have : ‖term c S s (v, k + 1)‖ ≤ x ^ (k + 2) := by
      simp only [term, norm_div, norm_mul]
      rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast (by linarith : (0 : ℝ) < qv v.1)), hx,
        ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      refine (div_le_self (by positivity) ?_).trans ((mul_le_of_le_one_left (by positivity)
        ((hc _ v.2).1 _)).trans_eq (by congr 1; simp; ring))
      rw [show (((k + 1 : ℕ) : ℂ) + 1) = ((k + 2 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      exact_mod_cast (by omega)
    refine this.trans ?_
    rw [pow_add, mul_comm]; gcongr
  have t0 : (term c S s (v, 0)).re = (w v).re * x := by
    simp only [term, zero_add, Nat.cast_zero, one_mul, div_one, (hc _ v.2).2]
    rw [show (qv v.1 : ℂ) ^ (-(s : ℂ)) = (x : ℂ) by
      rw [hx, Complex.ofReal_cpow (by linarith)]; push_cast; rfl, Complex.re_mul_ofReal]
  have tl := tsum_of_norm_bounded (hasSum_geometric_two.mul_left (x ^ 2)) nt
  rw [(hy.summable.prod_factor v).tsum_eq_zero_add, Complex.add_re, t0]
  have := (Complex.abs_re_le_norm _).trans tl
  have x2 : x ^ 2 ≤ (qv v.1 : ℝ) ^ (-(2 : ℝ)) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  linarith [(abs_le.1 this).1]
end RankinSelbergTheory
end
end
section
open Filter Topology
noncomputable section
namespace RankinSelbergTheory
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
theorem dens_of {ι : Type} {q : ι → ℝ} {z : ι → ℂ} {l : ℕ} (hl : 0 < l) (q0 : ∀ v, 0 < q v) (hz : ∀ v, z v ^ l = 1)
    (hs : ∀ s : ℝ, 1 < s → Summable fun v => q v ^ (-s)) (h : ∀ j, ∃ C, j < l → ∀ᶠ s : ℝ in 𝓝[>] 1,
      ∑' v, (z v ^ j).re * q v ^ (-s) ≤ (if j = 0 then Real.log (s - 1)⁻¹ else 0) + C) :
    ∃ C, ∀ᶠ s : ℝ in 𝓝[>] 1, ∑' v : {v // z v = 1}, q v ^ (-s) ≤ (l : ℝ)⁻¹ * Real.log (s - 1)⁻¹ + C := by
  classical
  choose C hC using h
  have lp : (0 : ℝ) < l := by exact_mod_cast hl
  refine ⟨(l : ℝ)⁻¹ * ∑ j ∈ Finset.range l, C j, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (eventually_all_finset (Finset.range l)).2 fun j hj =>
    hC j (Finset.mem_range.1 hj)] with s h e
  have e := Finset.sum_le_sum e
  have sw : ∀ j, Summable fun v => (z v ^ j).re * q v ^ (-s) := fun j => (hs s h).of_norm_bounded fun v => by
    have x := Real.rpow_pos_of_pos (q0 v) (-s)
    rw [norm_mul, Real.norm_of_nonneg x.le]
    refine mul_le_of_le_one_left x.le ((Complex.abs_re_le_norm _).trans ?_)
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one (hz v) hl.ne', one_pow]
  rw [← Summable.tsum_finsetSum fun j _ => sw j, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_range.2 hl)] at e
  rw [← mul_add, le_inv_mul_iff₀ lp]
  refine le_trans (le_of_eq ?_) e
  rw [show ∑' v : {v // z v = 1}, q v ^ (-s) = _ from tsum_subtype {v | z v = 1} fun v => q v ^ (-s), ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  rw [← Finset.sum_mul, ← Complex.re_sum, Set.indicator_apply]
  split_ifs with c
  · simp [show z v = 1 from c]
  · rw [geom_sum_eq c, hz]; simp
end RankinSelbergTheory
end
end

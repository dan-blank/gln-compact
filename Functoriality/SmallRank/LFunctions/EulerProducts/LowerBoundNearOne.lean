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

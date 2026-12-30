module
public import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.FirstStageStatement
import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.EvaluationDegree
import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.StepDegrees

public section

noncomputable section
namespace AbcNumberFields.BinaryForm.AlgebraAtPrime
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.BinaryForm

namespace OneCopyFirstOf

section General
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem dLe_of_le {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : O K dep} (hQ : Q ∈ weightedDegreeLE p dep K ω γ) :
    Q ∈ weightedDegreeLE p dep K ω γ' :=
  mem_dLe.2 fun a ha => (mem_dLe.1 hQ a ha).trans h

theorem algebraMap_mem_dLe (ω : ι → ℝ) (c : K) : algebraMap K (O K dep) c ∈ weightedDegreeLE p dep K ω 0 := by
  have h := dLe_pow (Submodule.zero_mem (weightedDegreeLE p dep K ω 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ h

theorem mul_dLe_mono (N : Submodule K (O K dep)) {c c' : ℝ} (h : c ≤ c') {x : O K dep}
    (hx : x ∈ N * weightedDegreeLE p dep K 1 c) : x ∈ N * weightedDegreeLE p dep K 1 c' :=
  Submodule.mul_le.2 (fun _ hu _ hv => Submodule.mul_mem_mul hu (dLe_of_le h hv)) hx

omit [Fact p.Prime] in
theorem mem_sup_mul (N N' : Submodule K (O K dep)) {c : ℝ} {x : O K dep} (hx : x ∈ N * weightedDegreeLE p dep K 1 c) :
    x ∈ (N' ⊔ N) * weightedDegreeLE p dep K 1 c :=
  Submodule.mul_le.2 (fun _ hu _ hv => Submodule.mul_mem_mul (Submodule.mem_sup_right hu) hv) hx

theorem mul_mem_mul_dLe (N : Submodule K (O K dep)) {c c' : ℝ} {x y : O K dep}
    (hx : x ∈ N * weightedDegreeLE p dep K 1 c) (hy : y ∈ weightedDegreeLE p dep K 1 c') : x * y ∈ N * weightedDegreeLE p dep K 1 (c + c') := by
  have h : N * weightedDegreeLE p dep K 1 c * weightedDegreeLE p dep K 1 c' ≤ N * weightedDegreeLE p dep K 1 (c + c') := by
    rw [mul_assoc]
    exact Submodule.mul_le.2 fun u hu v hv =>
      Submodule.mul_mem_mul hu (Submodule.mul_le.2 (fun f hf g hg => dLe_mul hf hg) hv)
  exact h (Submodule.mul_mem_mul hx hy)

theorem geomCofactor_mem {x y : O K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ weightedDegreeLE p dep K 1 c)
    (hy : y ∈ weightedDegreeLE p dep K 1 c) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) ∈ weightedDegreeLE p dep K 1 (n * c) := by
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  refine dLe_of_le ?_ (dLe_mul (dLe_pow hx i) (dLe_pow hy (n - 1 - i)))
  have h : (i : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.2 (by omega)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h hc

end General

theorem cofactor_le_oneCap {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * betaExp r s l m + leadPow q m * leadExp s l m +
        leadExp s l m * (leadPow q m + (r ^ 2 + 1) * r ^ 2 + 1) + κ ≤ oneCap q r s l m κ := by
  unfold oneCap
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have hg : betaExp r s l m ≤ TT m * (r * l) :=
    Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  have hG : leadExp s l m ≤ TT m * l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hC : 2 * (TT m * l) ≤ clearExp s l m := by
    unfold clearExp degBound
    nlinarith [Nat.zero_le (TT m * s)]
  have hr4 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hr4' : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hΨ : (r ^ 2 + 1) * r ^ 2 ≤ 2 * r ^ 4 := by nlinarith [Nat.one_le_pow 2 r (by omega)]
  have h1 : 2 * betaExp r s l m ≤ r ^ 4 * clearExp s l m := by
    calc 2 * betaExp r s l m ≤ r * (2 * (TT m * l)) := by nlinarith
      _ ≤ r ^ 4 * clearExp s l m := Nat.mul_le_mul hr4 hC
  have h2 : leadExp s l m * ((r ^ 2 + 1) * r ^ 2) ≤ r ^ 4 * clearExp s l m := by
    calc leadExp s l m * ((r ^ 2 + 1) * r ^ 2) ≤ TT m * l * (2 * r ^ 4) := Nat.mul_le_mul hG hΨ
      _ = r ^ 4 * (2 * (TT m * l)) := by ring
      _ ≤ r ^ 4 * clearExp s l m := Nat.mul_le_mul_left _ hC
  have h3 : leadExp s l m ≤ r ^ 4 * clearExp s l m :=
    (hG.trans (by omega)).trans (Nat.le_mul_of_pos_left _ hr4')
  set Y := leadPow q m + clearExp s l m + aExp q s l m + stageExp 1 q s l m κ (1 + 1) with hY
  have hY' : stageExp 1 q s l m κ (1 + 1) = 64 * (aExp q s l m + κ + 1) := by
    simp [stageExp, stepBase]
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hY1 : r ^ 4 * clearExp s l m ≤ q * r ^ 4 * Y :=
    calc r ^ 4 * clearExp s l m ≤ q * r ^ 4 * clearExp s l m := by nlinarith
      _ ≤ q * r ^ 4 * Y := Nat.mul_le_mul_left _ (by omega)
  have hY2 : aExp q s l m + κ ≤ q * r ^ 4 * Y := (show aExp q s l m + κ ≤ Y by omega).trans (Nat.le_mul_of_pos_left _ hqr)
  have hA : leadPow q m * leadExp s l m = aExp q s l m := rfl
  have e : leadExp s l m * (leadPow q m + (r ^ 2 + 1) * r ^ 2 + 1) =
      aExp q s l m + leadExp s l m * ((r ^ 2 + 1) * r ^ 2) + leadExp s l m := by
    rw [← hA]; ring
  rw [hA, e, show sizeBound 1 q r s l m κ = 100 * (q * r ^ 4 * Y) by unfold sizeBound; ring]
  omega

end OneCopyFirstOf

end AbcNumberFields.BinaryForm.AlgebraAtPrime

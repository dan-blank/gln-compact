import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Defs
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Weights.NumberField.Places

noncomputable section
namespace AutomorphicGLn.Converse
open AutomorphicGLn.Statement Filter Real
open Weights.Field (resDegree resDegree_pos)

variable {k : Type} [Field k] [NumberField k]

theorem prime_below (v : Place k) : (below v).Prime := Weights.Field.below_prime v

theorem two_le_placeNorm₃ (v : Place k) : 2 ≤ ResidueFieldSize v := Weights.Field.two_le_norm_place v

theorem placeNorm_pos₈ (v : Place k) : (0 : ℝ) < ResidueFieldSize v := mod_cast two_pos.trans_le (two_le_placeNorm₃ v)

theorem norm_le_primePower_size (n : Power k) : ResidueFieldSize n.1 ≤ size n := Nat.le_self_pow n.2.ne_zero _

theorem two_le_size (n : Power k) : 2 ≤ size n := (two_le_placeNorm₃ _).trans (norm_le_primePower_size n)

theorem size_pos (n : Power k) : (0 : ℝ) < size n := mod_cast two_pos.trans_le (two_le_size n)

@[simp] theorem exp_deg (n : Power k) : exp (deg n) = size n := exp_log (size_pos n)

theorem deg_eq (n : Power k) : deg n = (n.2 : ℕ) * log (ResidueFieldSize n.1) := by simp [deg, size]

theorem log_two_le_deg (n : Power k) : log 2 ≤ deg n := log_le_log two_pos (mod_cast two_le_size n)

theorem deg_pos (n : Power k) : 0 < deg n := (log_pos one_lt_two).trans_le (log_two_le_deg n)

theorem size_rpow (n : Power k) (s : ℝ) : (size n : ℝ) ^ s = exp (s * deg n) := by
  rw [rpow_def_of_pos (size_pos n), mul_comm, deg]

@[simp] theorem shift_zero (M : Power k → ℂ) : shift M 0 = M := by ext; simp [shift]

@[simp] theorem monomialDegree_single (n : Power k) (i : ℕ) : monomialDegree (Finsupp.single n i) = i * deg n := by
  simp [monomialDegree, Finsupp.weight_single]

theorem monomialDegree_nonneg (m : Power k →₀ ℕ) : 0 ≤ monomialDegree m := by
  rw [monomialDegree, Finsupp.weight_apply]; exact Finset.sum_nonneg fun n _ => nsmul_nonneg (deg_pos n).le _

theorem below_eq_minFac (n : Power k) : below n.1 = (size n).minFac := (Nat.pow_minFac n.2.ne_zero).symm

theorem eq_of_size_eq {n n' : Power k} (h : n.1 = n'.1) (e : size n = size n') : n = n' :=
  Prod.ext h (PNat.eq (Nat.pow_right_injective (two_le_placeNorm₃ n.1) (by simpa only [size, h] using e)))

variable (k) in
theorem finite_deg_le (x : ℝ) : {n : Power k | deg n ≤ x}.Finite := by
  refine ((Weights.Field.finite_placeNorm_le₂ k ⌊exp x⌋₊).prod
    ((Set.finite_Iic ⌊exp x⌋₊).preimage PNat.coe_injective.injOn)).subset fun n hn => ?_
  have : size n ≤ ⌊exp x⌋₊ := Nat.le_floor (exp_deg n ▸ exp_le_exp.2 hn)
  exact ⟨(norm_le_primePower_size n).trans this, (Nat.lt_pow_self (two_le_placeNorm₃ n.1)).le.trans this⟩

variable (k) in
def upTo (x : ℝ) : Finset (Power k) := (finite_deg_le k x).toFinset

@[simp] theorem mem_upTo {x : ℝ} {n : Power k} : n ∈ upTo k x ↔ deg n ≤ x := Set.Finite.mem_toFinset _

@[simp] theorem placeNorm_conj (v : Place k) : ResidueFieldSize (bar v) = ResidueFieldSize v := by
  unfold bar; split_ifs with h; exacts [h.choose_spec.2, rfl]

@[simp] theorem below_bar (v : Place k) : below (bar v) = below v := by simp [below]

@[simp] theorem size_conjPower (n : Power k) : size (conjPower n) = size n := by simp [size, conjPower]

@[simp] theorem deg_conjPower (n : Power k) : deg (conjPower n) = deg n := by simp [deg]

@[simp] theorem conjPower_fst (n : Power k) : (conjPower n).1 = bar n.1 := rfl

@[simp] theorem conjPower_snd (n : Power k) : (conjPower n).2 = n.2 := rfl

variable [IsImaginaryQuadratic k]

theorem card_le_two {p : ℕ} {s : Finset (Place k)} (h : ∀ v ∈ s, below v = p) : s.card ≤ 2 :=
  IsImaginaryQuadratic.degree (k := k) ▸ Weights.Field.card_le_finrank h

theorem bar_eq {v w : Place k} (ne : w ≠ v) (e : ResidueFieldSize w = ResidueFieldSize v) : bar v = w := by
  classical
  have h : ∃ w : Place k, w ≠ v ∧ ResidueFieldSize w = ResidueFieldSize v := ⟨w, ne, e⟩
  have ne' : bar v ≠ v := by simpa only [bar, h, ↓reduceDIte] using h.choose_spec.1
  by_contra n
  have := card_le_two (p := below v) (s := {bar v, w, v}) (by simp [below, e])
  rw [Finset.card_eq_three.2 ⟨_, _, _, n, ne', ne, rfl⟩] at this
  omega

@[simp] theorem bar_bar (v : Place k) : bar (bar v) = v := by
  by_cases h : bar v = v
  · rw [h, h]
  · exact bar_eq (Ne.symm h) (by simp)

@[simp] theorem conjPower_conjPower (n : Power k) : conjPower (conjPower n) = n := by simp [conjPower]

theorem sum_size_le (s : Finset (Power k)) {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) :
    ∑ n ∈ s, f (size n) ≤ 2 * ∑ m ∈ s.image size, f m := by
  classical
  rw [Finset.sum_comp, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf m)
  norm_cast
  rw [← Finset.card_image_of_injOn (f := Prod.fst) fun a ha b hb e => eq_of_size_eq e (by simp_all)]
  refine card_le_two (p := m.minFac) (Finset.forall_mem_image.2 fun n hn => ?_)
  rw [below_eq_minFac, (Finset.mem_filter.1 hn).2]

variable (k) in
theorem summable_deg {s : ℝ} (hs : 1 < s) : Summable fun n : Power k => exp (-s * deg n) := by
  refine summable_of_sum_le (c := 2 * ∑' m : ℕ, (m : ℝ) ^ (-s)) (fun _ => (exp_pos _).le) fun T => ?_
  simp only [← size_rpow]
  grw [sum_size_le T (f := fun m => (m : ℝ) ^ (-s)) fun _ => by positivity,
    (summable_nat_rpow.2 (neg_lt_neg hs)).sum_le_tsum _ fun _ _ => by positivity]

end AutomorphicGLn.Converse

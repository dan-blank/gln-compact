import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part04
import ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open Finset
variable {F : Type} [Field F] {v : AbsoluteValue F ℝ}

def residueCongruent (v : AbsoluteValue F ℝ) (a b : F) : Prop := v a ≤ 1 ∧ v (a - b) < 1

theorem abv_mul_le_one {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) : v (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one₀ ha (v.nonneg _) hb
theorem abv_mul_lt_one {a b : F} (ha : v a ≤ 1) (hb : v b < 1) : v (a * b) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right ha (v.nonneg _) hb
theorem abv_pow_le_one {a : F} (ha : v a ≤ 1) (n : ℕ) : v (a ^ n) ≤ 1 := by
  rw [map_pow]; exact pow_le_one₀ (v.nonneg _) ha
section
variable (h : IsNonarchimedean v)
include h
theorem abv_add_lt_of_lt {a b : F} {r : ℝ} (ha : v a < r) (hb : v b < r) : v (a + b) < r :=
  (h a b).trans_lt (max_lt ha hb)
theorem abv_add_le_of_le {a b : F} {r : ℝ} (ha : v a ≤ r) (hb : v b ≤ r) : v (a + b) ≤ r :=
  (h a b).trans (max_le ha hb)
theorem abv_sub_lt_of_lt {a b : F} {r : ℝ} (ha : v a < r) (hb : v b < r) : v (a - b) < r := by
  rw [sub_eq_add_neg]; exact abv_add_lt_of_lt h ha (by rwa [v.map_neg])
theorem abv_sub_le_of_le {a b : F} {r : ℝ} (ha : v a ≤ r) (hb : v b ≤ r) : v (a - b) ≤ r := by
  rw [sub_eq_add_neg]; exact abv_add_le_of_le h ha (by rwa [v.map_neg])
theorem abv_sum_le_of_forall_le₂ {ι : Type} (s : Finset ι) (f : ι → F) {r : ℝ} (hr : 0 ≤ r) (hf : ∀ i ∈ s, v (f i) ≤ r) :
    v (∑ i ∈ s, f i) ≤ r :=
  sum_induction f (fun a => v a ≤ r) (fun _ _ => abv_add_le_of_le h) (by simpa using hr) hf
theorem residueCongruent_add_of_abv_lt_one {a b : F} (ha : v a ≤ 1) (hb : v b < 1) : residueCongruent v (a + b) a :=
  ⟨abv_add_le_of_le h ha hb.le, by rwa [add_sub_cancel_left]⟩
theorem abv_eq_one_of_residueCongruent {a b : F} (e : residueCongruent v a b) (hb : v b = 1) : v a = 1 := by
  refine le_antisymm e.1 (not_lt.1 fun ha => ?_)
  have := abv_sub_lt_of_lt h ha e.2
  rw [sub_sub_cancel] at this; exact this.ne hb
def abvIntegerSubring₂ : Subring F where
  carrier := {a | v a ≤ 1}
  mul_mem' := abv_mul_le_one
  one_mem' := by simp
  add_mem' := abv_add_le_of_le h
  zero_mem' := by simp
  neg_mem' := fun ha => by simpa using ha

variable {p : ℕ} (hp : p.Prime) (hv : v (p : F) < 1)
include hp hv
theorem abv_natCast_eq_one_of_lt_prime {k : ℕ} (k0 : 0 < k) (kp : k < p) : v (k : F) = 1 := by
  refine le_antisymm (CompatibilityTheory.IsNonarchimedean.apply_natCast_le_one h) (not_lt.1 fun hk => ?_)
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 (Nat.coprime_of_lt_prime k0.ne' kp hp)
  have e := congrArg (Int.cast : ℤ → F) hab
  push_cast at e
  have := abv_add_lt_of_lt h (abv_mul_lt_one (a := (a : F)) (CompatibilityTheory.IsNonarchimedean.apply_intCast_le_one h) hv) (abv_mul_lt_one (a := (b : F)) (CompatibilityTheory.IsNonarchimedean.apply_intCast_le_one h) hk)
  rw [e] at this; simp at this

theorem abv_prod_one_add_sub_le_of_newton_sums (x : ℕ → F) (hx : ∀ i, v (x i) ≤ 1) {r : ℝ} (hr : 0 ≤ r) (hs : ∀ k, 0 < k → v (∑ i ∈ range p, x i ^ k) ≤ r) :
    v (∏ i ∈ range p, (1 + x i) - 1 - ∏ i ∈ range p, x i) ≤ r := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.pos).symm⟩
  let s : ℕ → F := fun k => ∑ t ∈ powersetCard k (univ : Finset (Fin (n + 1))), ∏ i ∈ t, x i
  have s1 : ∀ k, v (s k) ≤ 1 := fun k => abv_sum_le_of_forall_le₂ h _ _ zero_le_one fun t _ =>
    prod_induction _ (fun a => v a ≤ 1) (fun _ _ => abv_mul_le_one) (by simp) fun i _ => hx i
  have s2 : ∀ k, 0 < k → k < n + 1 → v (s k) ≤ r := by
    intro k k0 kp
    have e := congrArg (MvPolynomial.aeval (R := ℤ) fun i : Fin (n + 1) => x i) (MvPolynomial.mul_esymm_eq_sum (Fin (n + 1)) ℤ k)
    simp only [MvPolynomial.esymm, MvPolynomial.psum, map_mul, map_sum, map_prod, map_pow, map_neg, map_one, map_natCast,
      MvPolynomial.aeval_X] at e
    have e2 := congrArg v e
    rw [map_mul, abv_natCast_eq_one_of_lt_prime h hp hv k0 kp, one_mul, map_mul, map_pow, v.map_neg, map_one, one_pow, one_mul] at e2
    refine e2.trans_le (abv_sum_le_of_forall_le₂ h _ _ hr fun a ha => ?_)
    rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at ha
    rw [map_mul, map_mul, map_pow, v.map_neg, map_one, one_pow, one_mul, Fin.sum_univ_eq_sum_range (fun i => x i ^ a.2)]
    have := mul_le_mul (s1 a.1) (hs a.2 (by omega)) (v.nonneg _) zero_le_one
    rwa [one_mul] at this
  rw [← Fin.prod_univ_eq_prod_range (fun i => 1 + x i), ← Fin.prod_univ_eq_prod_range x, prod_one_add, sum_powerset,
    sum_range_succ, powersetCard_self, sum_singleton, card_univ, Fintype.card_fin, sum_range_succ', powersetCard_zero,
    sum_singleton, prod_empty]
  rw [show ∀ a b : F, a + 1 + b - 1 - b = a from fun a b => by ring]
  exact abv_sum_le_of_forall_le₂ h _ _ hr fun k hk => s2 (k + 1) k.succ_pos (by simpa using hk)

end
end ProPGrothendieck.CurveTowers.F

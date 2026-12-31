import Mathlib
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Mathlib.FieldTheory.KummerExtension
section
open Polynomial
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
def lu (a q : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => a
  | n + 2 => a * lu a q (n + 1) - q * lu a q n

theorem pow_add_pow_eq_lucas {R : Type*} [CommRing R] {A B : R} {a q : ℤ} (h1 : A + B = a) (h2 : A * B = q) (n : ℕ) :
    A ^ n + B ^ n = lu a q n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lu]
  | one => simpa [lu] using h1
  | more n i1 i2 =>
    simp only [lu, Int.cast_sub, Int.cast_mul, ← i1, ← i2, ← h1, ← h2]
    ring

theorem trace_pow_eq_lucas {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) {a q : ℤ} (h1 : M.trace = a) (h2 : M.det = q)
    (n : ℕ) : (M ^ n).trace = lu a q n := by
  have ch : M * M = (a : R) • M - (q : R) • 1 := by
    rw [← h1, ← h2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
  induction n using Nat.twoStepInduction with
  | zero => simp [lu, Matrix.trace_one]
  | one => simpa [lu] using h1
  | more n i1 i2 =>
    have : M ^ (n + 2) = (a : R) • M ^ (n + 1) - (q : R) • M ^ n := by
      rw [pow_add, pow_two, ch, mul_sub, pow_succ]
      simp
    rw [this, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, i2, i1]
    simp [lu]

def rt (c : ℂ) : Multiset ℂ := (X ^ 2 - C c * X + 1 : ℂ[X]).roots

theorem roots_eq_pair {α β c : ℂ} (h1 : α + β = c) (h2 : α * β = 1) : rt c = {α, β} := by
  have : (X ^ 2 - C c * X + 1 : ℂ[X]) = (X - C α) * (X - C β) := by
    rw [← h1, ← C_1, ← h2]
    simp only [C_add, C_mul]
    ring
  rw [rt, this]
  have := roots_multiset_prod_X_sub_C ({α, β} : Multiset ℂ)
  simpa using this

theorem exists_roots_eq_pair (c : ℂ) : ∃ α β, α + β = c ∧ α * β = 1 ∧ rt c = {α, β} := by
  have hd : (X ^ 2 - C c * X + 1 : ℂ[X]).degree ≠ 0 := by
    have h2 : (X ^ 2 - C c * X + 1 : ℂ[X]).natDegree = 2 := by compute_degree!
    intro h
    have := natDegree_eq_zero_iff_degree_le_zero.2 h.le
    omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hd
  simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] at hα
  have a0 : α ≠ 0 := fun e => by simp [e] at hα
  refine ⟨α, α⁻¹, ?_, mul_inv_cancel₀ a0, roots_eq_pair ?_ (mul_inv_cancel₀ a0)⟩ <;>
  · field_simp
    linear_combination hα
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
section
open scoped NumberField Classical ComplexConjugate
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace TotallyRealModularity.TwoPowerRootsOfUnity

def IsTwoPowerRootOfUnity (x : Qb) : Prop := ∃ n : ℕ, x ^ 2 ^ n = 1

lemma IsTwoPowerRootOfUnity.inv {x : Qb} (h : IsTwoPowerRootOfUnity x) : IsTwoPowerRootOfUnity x⁻¹ := by
  obtain ⟨n, e⟩ := h; exact ⟨n, by rw [inv_pow, e, inv_one]⟩

lemma IsTwoPowerRootOfUnity.map {x : Qb} (h : IsTwoPowerRootOfUnity x) (g : G) : IsTwoPowerRootOfUnity (g x) := by
  obtain ⟨n, e⟩ := h; exact ⟨n, by rw [← map_pow, e, map_one]⟩

lemma eq_or_eq_neg_of_sq_eq₂ {x y : Qb} (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := sq_eq_sq_iff_eq_or_eq_neg.1 h

lemma conj_ex : ∃ (ι : Qb →+* ℂ) (c : G), ∀ x, ι (c x) = conj (ι x) := by
  let ι : Qb →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let _ : Algebra Qb ℂ := ι.toRingHom.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  refine ⟨ι.toRingHom, (Complex.conjAe.restrictScalars ℚ).restrictNormal Qb, fun x => ?_⟩
  exact AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) Qb x

lemma complexConj_rootOfUnity_eq_inv {ι : Qb →+* ℂ} {c : G} (h : ∀ x, ι (c x) = conj (ι x)) {x : Qb} (hx : IsTwoPowerRootOfUnity x) : c x = x⁻¹ := by
  obtain ⟨n, e⟩ := hx
  apply ι.injective
  have e1 : ι x ^ 2 ^ n = 1 := by rw [← map_pow, e, map_one]
  have e2 : ‖ι x‖ = 1 := Complex.norm_eq_one_of_pow_eq_one e1 (by positivity)
  rw [h, map_inv₀, Complex.inv_eq_conj e2]

lemma pos_roots (ι : Qb →+* ℂ) (q : ℕ) (hq : 1 < q) : ∃ a : ℕ → Qb, a 0 = q ∧ (∀ n, a (n + 1) ^ 2 = a n) ∧
    ∀ n, ∃ r : ℝ, 0 < r ∧ ι (a n) = r := by
  let S := {x : Qb // ∃ r : ℝ, 0 < r ∧ ι x = r}
  have st : ∀ x : S, ∃ y : S, y.1 ^ 2 = x.1 := fun ⟨x, r, hr, e⟩ => by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x (n := 2) (by norm_num)
    have e1 : ι y ^ 2 = ((Real.sqrt r : ℝ) : ℂ) ^ 2 := by
      rw [← map_pow, hy, e, ← Complex.ofReal_pow, Real.sq_sqrt hr.le]
    have hs := Real.sqrt_pos.2 hr
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e1 with e2 | e2
    · exact ⟨⟨y, _, hs, e2⟩, hy⟩
    · exact ⟨⟨-y, _, hs, by rw [map_neg, e2, neg_neg]⟩, by simpa using hy⟩
  choose f hf using st
  let s0 : S := ⟨q, (q : ℝ), by exact_mod_cast (by omega : 0 < q), by simp⟩
  let a : ℕ → S := fun n => Nat.rec s0 (fun _ x => f x) n
  exact ⟨fun n => (a n).1, rfl, fun n => hf (a n), fun n => (a n).2⟩

lemma neg_roots : ∃ z : ℕ → Qb, z 0 = -1 ∧ ∀ n, z (n + 1) ^ 2 = z n := by
  have st : ∀ x : Qb, ∃ y : Qb, y ^ 2 = x := fun x => IsAlgClosed.exists_pow_nat_eq x (by norm_num)
  choose f hf using st
  exact ⟨fun n => Nat.rec (-1) (fun _ x => f x) n, rfl, fun n => hf _⟩

lemma pow_tower {a : ℕ → Qb} (h : ∀ n, a (n + 1) ^ 2 = a n) (n : ℕ) : a n ^ 2 ^ n = a 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ 2 n, mul_comm, pow_mul, h, ih]

lemma not_all_z {z : ℕ → Qb} (h0 : z 0 = -1) (h : ∀ n, z (n + 1) ^ 2 = z n) (K : Fld) [FiniteDimensional ℚ K] :
    ∃ n, z n ∉ K := by
  by_contra! hc
  have hn := Nat.lt_two_pow_self (n := Module.finrank ℚ K)
  set n := Module.finrank ℚ K
  have e1 : z n ^ 2 ^ n = -1 := by rw [pow_tower h, h0]
  have ne : (-1 : Qb) ≠ 1 := by norm_num
  have ho : orderOf (z n) = 2 ^ (n + 1) := orderOf_eq_prime_pow (p := 2) (by rw [e1]; exact ne)
    (by rw [pow_succ, pow_mul, e1]; norm_num)
  have hp : IsPrimitiveRoot (z n) (2 ^ (n + 1)) := ho ▸ IsPrimitiveRoot.orderOf (z n)
  have hm := Polynomial.cyclotomic_eq_minpoly_rat hp (by positivity)
  have hd : (minpoly ℚ (z n)).natDegree ≤ n := by
    have e : minpoly ℚ (z n) = minpoly ℚ (⟨z n, hc n⟩ : K) :=
      minpoly.algebraMap_eq (algebraMap K Qb).injective ⟨z n, hc n⟩
    rw [e]; exact minpoly.natDegree_le (A := ℚ) (⟨z n, hc n⟩ : K)
  rw [← hm, Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow_succ Nat.prime_two] at hd
  simp at hd
  omega

lemma not_all_a {a : ℕ → Qb} {q : ℕ} (hq : 1 < q) (h0 : a 0 = q) (h : ∀ n, a (n + 1) ^ 2 = a n) (K : Fld)
    [FiniteDimensional ℚ K] : ∃ n, a n ∉ K := by
  by_contra! hc
  set D := Module.finrank ℚ K
  have hD : 0 < D := Module.finrank_pos
  have hn := Nat.lt_two_pow_self (n := q ^ D)
  set n := q ^ D
  let y : K := ⟨a n, hc n⟩
  have e1 : y ^ 2 ^ n = algebraMap ℚ K q := by
    apply Subtype.ext
    simp only [y]
    simpa [h0] using pow_tower h n
  have e2 : (Algebra.norm ℚ y) ^ 2 ^ n = (n : ℚ) := by
    rw [← map_pow, e1, Algebra.norm_algebraMap]
    simp [n, D]
  have hi : IsIntegral ℤ (Algebra.norm ℚ y) := by
    refine IsIntegral.of_pow (n := 2 ^ n) (by positivity) ?_
    have e0 : (n : ℚ) = algebraMap ℤ ℚ (n : ℤ) := by simp
    rw [e2, e0]; exact isIntegral_algebraMap
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have e3 : t ^ 2 ^ n = (n : ℤ) := by
    have : ((t ^ 2 ^ n : ℤ) : ℚ) = ((n : ℤ) : ℚ) := by
      push_cast; rw [← e2, ← ht]; simp
    exact_mod_cast this
  have n1 : 1 < n := Nat.one_lt_pow hD.ne' hq
  have t2 : 2 ≤ |t| := by
    by_contra! c
    have : |t| = 0 ∨ |t| = 1 := by have := abs_nonneg t; omega
    have e4 : |t| ^ 2 ^ n = (n : ℤ) := by rw [← abs_pow, e3]; simp
    rcases this with c | c <;> rw [c] at e4
    · rw [zero_pow (by positivity)] at e4; omega
    · rw [one_pow] at e4; omega
  have e5 : (2 : ℤ) ^ 2 ^ n ≤ (n : ℤ) := by
    have := pow_le_pow_left₀ (by norm_num) t2 (2 ^ n)
    rwa [← abs_pow, e3, Nat.abs_cast] at this
  have e6 : (n : ℤ) < 2 ^ n := by exact_mod_cast hn
  have e7 : (2 : ℤ) ^ n ≤ 2 ^ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.lt_two_pow_self (n := n)).le
  omega

end TotallyRealModularity.TwoPowerRootsOfUnity
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace TotallyRealModularity.TwoPowerRootsOfUnity

lemma inv_app (c : G) {x y : Qb} (h : c y = x) : c⁻¹ x = y := by
  rw [← h]; exact c.symm_apply_apply y

lemma conj_same {c : G} (hc : ∀ x, IsTwoPowerRootOfUnity x → c x = x⁻¹) (g : G) {x : Qb} (hx : IsTwoPowerRootOfUnity x) : (c * g * c⁻¹) x = g x := by
  have e1 : c⁻¹ x = x⁻¹ := inv_app c (by rw [hc _ hx.inv, inv_inv])
  change c (g (c⁻¹ x)) = g x
  rw [e1, map_inv₀, hc _ (hx.map g).inv, inv_inv]

lemma comm_fix {c : G} (hc : ∀ x, IsTwoPowerRootOfUnity x → c x = x⁻¹) (g : G) {x : Qb} (hx : IsTwoPowerRootOfUnity x) :
    (g * (c * g * c⁻¹)⁻¹) x = x := by
  set g' := c * g * c⁻¹
  have hy : IsTwoPowerRootOfUnity (g'⁻¹ x) := hx.map _
  change g (g'⁻¹ x) = x
  rw [← conj_same hc g hy]
  exact g'.apply_symm_apply x

lemma moved {c : G} (hc : ∀ x, IsTwoPowerRootOfUnity x → c x = x⁻¹) {a : ℕ → Qb} {q : ℕ} (hq : 1 < q) (h0 : a 0 = q)
    (h : ∀ n, a (n + 1) ^ 2 = a n) (ha : ∀ n, c (a n) = a n) {N : Fld} (hN : IsGaloisOverRat₂ N) {g : G} (hg : g ∈ Gal N) {n : ℕ}
    (hm : g (a n) ≠ a n) : ∃ u ∈ Gal N, (∀ x, IsTwoPowerRootOfUnity x → u x = x) ∧ u (a (n + 1)) ≠ a (n + 1) := by
  set A := a (n + 1) with hA
  have hA0 : A ≠ 0 := by
    intro e
    have := pow_tower h (n + 1)
    rw [← hA, e, zero_pow (by positivity), h0] at this
    have : (q : Qb) = 0 := this.symm
    have : q = 0 := by exact_mod_cast this
    omega
  set ρ := g A / A with hρ
  have e1 : g A = ρ * A := by rw [hρ, div_mul_cancel₀ _ hA0]
  have hrt : IsTwoPowerRootOfUnity ρ := ⟨n + 1, by
    have := pow_tower h (n + 1)
    rw [hρ, div_pow, ← map_pow, ← hA] at *
    rw [this, h0, map_natCast, div_self]
    exact_mod_cast (by omega : q ≠ 0)⟩
  have hρ2 : ρ ^ 2 ≠ 1 := by
    intro e
    apply hm
    rw [← h n, map_pow, ← hA, e1, mul_pow, e, one_mul]
  set g' := c * g * c⁻¹ with hg'
  have hcA : c⁻¹ A = A := inv_app c (ha (n + 1))
  have e2 : g' A = ρ⁻¹ * A := by
    change c (g (c⁻¹ A)) = _
    rw [hcA, e1, map_mul, hc _ hrt, ha]
  refine ⟨g * g'⁻¹, (Gal N).mul_mem hg ((Gal N).inv_mem (hN c g hg)), fun x hx => comm_fix hc g hx, fun e => hρ2 ?_⟩
  have e3 : (g * g'⁻¹) (g' A) = g A := by
    change g (g'⁻¹ (g' A)) = _
    rw [show g'⁻¹ (g' A) = A from g'.symm_apply_apply A]
  rw [e2, map_mul, comm_fix hc g hrt.inv, e, e1] at e3
  have hρ0 : ρ ≠ 0 := by
    intro e0; rw [e0] at e1; simp at e1; exact hA0 e1
  have e4 := mul_right_cancel₀ hA0 e3
  field_simp at e4
  rw [← e4]

lemma pow_fix {a : ℕ → Qb} {q : ℕ} (h0 : a 0 = q) (h : ∀ n, a (n + 1) ^ 2 = a n) (g : G) (n : ℕ) :
    ∃ s, (g ^ 2 ^ s) (a n) = a n := by
  induction n with
  | zero => exact ⟨0, by rw [h0]; simp⟩
  | succ n ih =>
    obtain ⟨s, e⟩ := ih
    refine ⟨s + 1, ?_⟩
    have e1 : ((g ^ 2 ^ s) (a (n + 1))) ^ 2 = a (n + 1) ^ 2 := by rw [← map_pow, h, e]
    have e2 : g ^ 2 ^ (s + 1) = (g ^ 2 ^ s) * (g ^ 2 ^ s) := by rw [pow_succ, pow_mul, sq]
    rw [e2]
    change (g ^ 2 ^ s) ((g ^ 2 ^ s) (a (n + 1))) = _
    rcases eq_or_eq_neg_of_sq_eq₂ e1 with e3 | e3 <;> rw [e3]
    · exact e3
    · rw [map_neg, e3, neg_neg]

lemma pow_fix' {g : G} {x : Qb} {s : ℕ} (e : (g ^ 2 ^ s) x = x) (t : ℕ) : (g ^ 2 ^ (s + t)) x = x := by
  induction t with
  | zero => simpa using e
  | succ t ih =>
    have e2 : g ^ 2 ^ (s + (t + 1)) = (g ^ 2 ^ (s + t)) * (g ^ 2 ^ (s + t)) := by
      rw [← add_assoc, pow_succ 2 (s + t), pow_mul, sq]
    rw [e2]
    change (g ^ 2 ^ (s + t)) ((g ^ 2 ^ (s + t)) x) = _
    rw [ih, ih]

lemma lev_step {z : ℕ → Qb} (h0 : z 0 = -1) (h : ∀ n, z (n + 1) ^ 2 = z n) {g : G} (hi : g (z 1) = z 1) {n : ℕ}
    (hl : g (z n) = -z n) : (g * g) (z (n + 1)) = -z (n + 1) := by
  have i2 : z 1 ^ 2 = -1 := by rw [h 0, h0]
  have e1 : (g (z (n + 1))) ^ 2 = (z 1 * z (n + 1)) ^ 2 := by
    rw [← map_pow, h, hl, mul_pow, i2, h]; ring
  change g (g (z (n + 1))) = _
  rcases eq_or_eq_neg_of_sq_eq₂ e1 with e | e <;> rw [e] <;> simp only [map_mul, map_neg, hi, e] <;>
    linear_combination z (n + 1) * i2

lemma lev_pow {z : ℕ → Qb} (h0 : z 0 = -1) (h : ∀ n, z (n + 1) ^ 2 = z n) {g : G} (hi : g (z 1) = z 1) {n : ℕ}
    (hl : g (z n) = -z n) (s : ℕ) : (g ^ 2 ^ s) (z 1) = z 1 ∧ (g ^ 2 ^ s) (z (n + s)) = -z (n + s) := by
  induction s with
  | zero => simpa using ⟨hi, hl⟩
  | succ s ih =>
    have e2 : g ^ 2 ^ (s + 1) = (g ^ 2 ^ s) * (g ^ 2 ^ s) := by rw [pow_succ, pow_mul, sq]
    rw [e2]
    exact ⟨by change (g ^ 2 ^ s) ((g ^ 2 ^ s) (z 1)) = _; rw [ih.1, ih.1], lev_step h0 h ih.1 ih.2⟩

lemma half_pow {a : ℕ → Qb} {u : G} (h : ∀ n, a (n + 1) ^ 2 = a n) (hu : ∀ x, IsTwoPowerRootOfUnity x → u x = x) {W : ℕ}
    (h0 : ∀ n, a n ≠ 0) (hl : u (a (W + 1)) = -a (W + 1)) (i : ℕ) :
    (u ^ 2 ^ i) (a (W + 1 + i)) = -a (W + 1 + i) := by
  have hp : ∀ k (x : Qb), IsTwoPowerRootOfUnity x → (u ^ k) x = x := by
    intro k x hx
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; change (u ^ k) (u x) = x; rw [hu x hx, ih]
  induction i with
  | zero => simpa using hl
  | succ i ih =>
    set A := a (W + 1 + (i + 1)) with hA
    have e0 : A ^ 2 = a (W + 1 + i) := h _
    have hA0 : A ≠ 0 := h0 _
    set v := u ^ 2 ^ i with hv
    set τ := v A / A with hτ
    have e1 : v A = τ * A := by rw [hτ, div_mul_cancel₀ _ hA0]
    have e2 : τ ^ 2 = -1 := by
      have : (v A) ^ 2 = -A ^ 2 := by rw [← map_pow, e0, ih]
      rw [e1, mul_pow] at this
      exact mul_right_cancel₀ (pow_ne_zero 2 hA0) (by rw [this]; ring)
    have hr : IsTwoPowerRootOfUnity τ := ⟨2, by rw [show 2 ^ 2 = 2 * 2 by norm_num, pow_mul, e2]; norm_num⟩
    have e3 : u ^ 2 ^ (i + 1) = v * v := by rw [pow_succ, pow_mul, sq]
    rw [e3]
    change v (v A) = _
    rw [e1, map_mul, hp _ _ hr, e1]
    linear_combination A * e2

lemma correct {a : ℕ → Qb} {u σ : G} {N : Fld} (h : ∀ n, a (n + 1) ^ 2 = a n) (h0 : ∀ n, a n ≠ 0)
    (hu : ∀ x, IsTwoPowerRootOfUnity x → u x = x) (huN : u ∈ Gal N) {W : ℕ} (hl : u (a (W + 1)) = -a (W + 1)) (hσ : σ ∈ Gal N)
    (hf : σ (a W) = a W) (i : ℕ) :
    ∃ τ ∈ Gal N, (∀ x, IsTwoPowerRootOfUnity x → τ x = σ x) ∧ τ (a (W + i)) = a (W + i) := by
  have hp : ∀ k (x : Qb), IsTwoPowerRootOfUnity x → (u ^ k) x = x := by
    intro k x hx
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; change (u ^ k) (u x) = x; rw [hu x hx, ih]
  induction i with
  | zero => exact ⟨σ, hσ, fun _ _ => rfl, hf⟩
  | succ i ih =>
    obtain ⟨τ, hτ, e1, e2⟩ := ih
    have e3 : (τ (a (W + 1 + i))) ^ 2 = a (W + 1 + i) ^ 2 := by
      rw [← map_pow, show W + 1 + i = W + i + 1 by omega, h, e2]
    have e4 : W + (i + 1) = W + 1 + i := by omega
    rw [e4]
    rcases eq_or_eq_neg_of_sq_eq₂ e3 with e | e
    · exact ⟨τ, hτ, e1, e⟩
    · refine ⟨u ^ 2 ^ i * τ, (Gal N).mul_mem ((Gal N).pow_mem huN _) hτ, fun x hx => ?_, ?_⟩
      · change (u ^ 2 ^ i) (τ x) = _
        rw [e1 x hx, hp _ _ (hx.map σ)]
      · change (u ^ 2 ^ i) (τ (a (W + 1 + i))) = _
        rw [e, map_neg, half_pow h hu h0 hl i, neg_neg]

theorem core (q : ℕ) (hq : 1 < q) (N : Fld) (fN : FiniteDimensional ℚ N) :
    ∃ (b : ℕ) (z a : Qb) (σ : G), σ ∈ Gal N ∧ z ^ 2 ^ b = -1 ∧ a ^ 2 ^ b = q ∧ σ z = -z ∧ σ a = a := by
  obtain ⟨ι, c, hι⟩ := conj_ex
  obtain ⟨a, a0, ha, hr⟩ := pos_roots ι q hq
  obtain ⟨z, z0, hz⟩ := neg_roots
  have hc : ∀ x, IsTwoPowerRootOfUnity x → c x = x⁻¹ := fun x hx => complexConj_rootOfUnity_eq_inv hι hx
  have hca : ∀ n, c (a n) = a n := fun n => by
    obtain ⟨r, -, e⟩ := hr n
    apply ι.injective
    rw [hι, e, Complex.conj_ofReal]
  have hne : ∀ n, a n ≠ 0 := fun n e => by
    obtain ⟨r, h1, e1⟩ := hr n
    rw [e, map_zero] at e1
    have : r = 0 := by exact_mod_cast e1.symm
    exact h1.ne' this
  have fA : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {z 1}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (z 1))
  obtain ⟨M, fM, hNM, hM⟩ := exists_normal (N ⊔ IntermediateField.adjoin ℚ {z 1})
  have hMN : N ≤ M := le_sup_left.trans hNM
  have hiM : z 1 ∈ M := hNM (le_sup_right (a := N) (IntermediateField.mem_adjoin_simple_self ℚ (z 1)))
  have hMG : Gal M ≤ Gal N := Gal_anti hMN
  have hex := not_all_z z0 hz M
  set k := Nat.find hex
  have hk : z k ∉ M := Nat.find_spec hex
  have hk2 : 2 ≤ k := by
    by_contra hc2
    have : k = 0 ∨ k = 1 := by omega
    rcases this with e | e <;> rw [e] at hk
    · exact hk (by rw [z0]; exact M.neg_mem M.one_mem)
    · exact hk hiM
  have hk1 : z (k - 1) ∈ M := not_not.1 (Nat.find_min hex (by omega))
  obtain ⟨g₀, hg₀, hgm⟩ : ∃ g ∈ Gal M, g (z k) ≠ z k := by
    by_contra! c2; exact hk (mem_of_fixed c2)
  have hl₀ : g₀ (z k) = -z k := by
    have e : (g₀ (z k)) ^ 2 = z k ^ 2 := by
      have e1 := hz (k - 1)
      rw [show k - 1 + 1 = k by omega] at e1
      rw [← map_pow, e1, mem_Gal.1 hg₀ _ hk1]
    exact (eq_or_eq_neg_of_sq_eq₂ e).resolve_left hgm
  have hi₀ : g₀ (z 1) = z 1 := mem_Gal.1 hg₀ _ hiM
  obtain ⟨n, hn⟩ := not_all_a hq a0 ha M
  obtain ⟨g₁, hg₁, hgn⟩ : ∃ g ∈ Gal M, g (a n) ≠ a n := by
    by_contra! c2; exact hn (mem_of_fixed c2)
  obtain ⟨u, huM, hu, hum⟩ := moved hc hq a0 ha hca hM hg₁ hgn
  have hex2 : ∃ n, u (a n) ≠ a n := ⟨_, hum⟩
  set E := Nat.find hex2
  have hE : u (a E) ≠ a E := Nat.find_spec hex2
  have hE0 : E ≠ 0 := fun e => hE (by rw [e, a0]; simp)
  obtain ⟨W, hW⟩ : ∃ W, E = W + 1 := ⟨E - 1, by omega⟩
  have hfW : u (a W) = a W := not_not.1 (Nat.find_min hex2 (by omega))
  have hl : u (a (W + 1)) = -a (W + 1) := by
    rw [hW] at hE
    have e : (u (a (W + 1))) ^ 2 = a (W + 1) ^ 2 := by rw [← map_pow, ha, hfW]
    exact (eq_or_eq_neg_of_sq_eq₂ e).resolve_left hE
  obtain ⟨s, hs⟩ := pow_fix a0 ha g₀ W
  have h2 := lev_pow z0 hz hi₀ hl₀ (s + W)
  have h3 := pow_fix' hs W
  obtain ⟨τ, hτ, t1, t2⟩ := correct (σ := g₀ ^ 2 ^ (s + W)) ha hne hu (hMG huM) hl
    (hMG ((Gal M).pow_mem hg₀ _)) h3 (k + (s + W) - W)
  have hb : W + (k + (s + W) - W) = k + (s + W) := by omega
  rw [hb] at t2
  have hzr : IsTwoPowerRootOfUnity (z (k + (s + W))) := ⟨k + (s + W) + 1, by
    rw [pow_succ, pow_mul, pow_tower hz, z0]; norm_num⟩
  refine ⟨k + (s + W), z (k + (s + W)), a (k + (s + W)), τ, hτ, by rw [pow_tower hz, z0], by rw [pow_tower ha, a0],
    by rw [t1 _ hzr]; exact h2.2, t2⟩

end TotallyRealModularity.TwoPowerRootsOfUnity
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace TotallyRealModularity.TwoPowerRootsOfUnity

lemma odd_of_frob {q b l : ℕ} {z a : Qb} {σ φ : G} {N' : Fld} {P : Ideal Zb} (hb1 : z ^ 2 ^ b = -1) (hb2 : a ^ 2 ^ b = q)
    (hs1 : σ z = -z) (hs2 : σ a = a) (hz : z ∈ N') (ha : a ∈ N') (hl : l.Prime) (hd : ¬ l ∣ 2 * q) (hP : P.IsMaximal)
    (hlP : (l : Zb) ∈ P) (hF : IsFrob ⊥ P φ) (hφ : σ⁻¹ * φ ∈ Gal N') : Odd (orderOf (q : ZMod (l ^ 2))) := by
  have fix : ∀ x ∈ N', φ x = σ x := fun x hx => by
    have e : σ⁻¹ (φ x) = x := mem_Gal.1 hφ x hx
    have : σ (σ⁻¹ (φ x)) = φ x := σ.apply_symm_apply _
    rw [← this, e]
  have hl2 : ¬ l ∣ 2 := fun h => hd (h.mul_right q)
  have hlq : ¬ l ∣ q := fun h => hd (h.mul_left 2)
  have iz : IsIntegral ℤ z := by
    refine IsIntegral.of_pow (n := 2 ^ b) (by positivity) ?_
    rw [hb1]; exact isIntegral_one.neg
  have ia : IsIntegral ℤ a := by
    refine IsIntegral.of_pow (n := 2 ^ b) (by positivity) ?_
    rw [hb2]; exact isIntegral_algebraMap (R := ℤ) (A := Qb) (x := (q : ℤ)) |> fun h => by simpa using h
  let Z : Zb := ⟨z, iz⟩
  let A : Zb := ⟨a, ia⟩
  have cardl := card_bot hl hP hlP
  have f1 := hF.2 Z
  have f2 := hF.2 A
  rw [cardl] at f1 f2
  have eZ : φ • Z = -Z := NumberField.RingOfIntegers.ext (by
    change φ z = -z
    rw [fix z hz, hs1])
  have eA : φ • A = A := NumberField.RingOfIntegers.ext (by
    change φ a = a
    rw [fix a ha, hs2])
  have : P.IsPrime := hP.isPrime
  let _ : Field (Zb ⧸ P) := Ideal.Quotient.field P
  let π : Zb →+* Zb ⧸ P := Ideal.Quotient.mk P
  have z1 : Z ^ 2 ^ b = -1 := NumberField.RingOfIntegers.ext (by
    change z ^ 2 ^ b = -1
    exact hb1)
  have a1 : A ^ 2 ^ b = q := NumberField.RingOfIntegers.ext (by
    change a ^ 2 ^ b = q
    rw [hb2])
  set w := π Z with hw
  set y := π A with hy
  have w1 : w ^ 2 ^ b = -1 := by rw [hw, ← map_pow, z1]; simp
  have y1 : y ^ 2 ^ b = (q : Zb ⧸ P) := by rw [hy, ← map_pow, a1]; simp
  have w2 : w ^ l = -w := by
    have := (Ideal.Quotient.eq_zero_iff_mem).2 f1
    rw [eZ, map_sub, map_neg, map_pow] at this
    linear_combination -this
  have y2 : y ^ l = y := by
    have := (Ideal.Quotient.eq_zero_iff_mem).2 f2
    rw [eA, map_sub, map_pow] at this
    linear_combination -this
  have two : (2 : Zb ⧸ P) ≠ 0 := fun e => by
    have : ((2 : ℤ) : Zb) ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_intCast]; simpa using e
    exact hl2 (by exact_mod_cast (int_mem hl hP hlP 2).1 this)
  have qn : (q : Zb ⧸ P) ≠ 0 := fun e => by
    have : ((q : ℤ) : Zb) ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]; simpa using e
    exact hlq (by exact_mod_cast (int_mem hl hP hlP q).1 this)
  have m1 : (-1 : Zb ⧸ P) ≠ 1 := fun e => two (by linear_combination -e)
  have w0 : w ≠ 0 := fun e => by
    rw [e, zero_pow (by positivity)] at w1
    exact (neg_ne_zero.2 one_ne_zero) w1.symm
  have y0 : y ≠ 0 := fun e => by
    rw [e, zero_pow (by positivity)] at y1
    exact qn y1.symm
  obtain ⟨k, hk⟩ : ∃ k, l = k + 1 := ⟨l - 1, by have := hl.pos; omega⟩
  have w3 : w ^ k = -1 := by
    rw [hk, pow_succ] at w2
    exact mul_right_cancel₀ w0 (by rw [w2]; ring)
  have y3 : y ^ k = 1 := by
    rw [hk, pow_succ] at y2
    exact mul_right_cancel₀ y0 (by rw [y2]; ring)
  have ho : orderOf w = 2 ^ (b + 1) := orderOf_eq_prime_pow (p := 2) (by rw [w1]; exact m1)
    (by rw [pow_succ, pow_mul, w1]; norm_num)
  have d1 : 2 ^ (b + 1) ∣ k * 2 := by
    rw [← ho]; exact orderOf_dvd_of_pow_eq_one (by rw [pow_mul, w3]; norm_num)
  have d2 : ¬ 2 ^ (b + 1) ∣ k := fun h => m1 (by
    rw [← w3]; exact orderOf_dvd_iff_pow_eq_one.1 (ho ▸ h))
  obtain ⟨m, hm⟩ : 2 ^ b ∣ k := by
    rw [pow_succ] at d1
    exact Nat.dvd_of_mul_dvd_mul_right (by norm_num) d1
  have modd : Odd m := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨t, rfl⟩
    exact d2 ⟨t, by rw [hm, pow_succ]; ring⟩
  have q1 : (q : Zb ⧸ P) ^ m = 1 := by
    rw [← y1, ← pow_mul, ← hm, y3]
  have dv : (l : ℤ) ∣ (q : ℤ) ^ m - 1 := by
    refine (int_mem hl hP hlP _).1 ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have e : (Ideal.Quotient.mk P) (((q : ℤ) ^ m - 1 : ℤ) : Zb) = (q : Zb ⧸ P) ^ m - 1 := by simp
    rw [e, q1, sub_self]
  have dv2 := dvd_sub_pow_of_dvd_sub (R := ℤ) (p := l) (a := (q : ℤ) ^ m) (b := 1) dv 1
  have q2 : (q : ZMod (l ^ 2)) ^ (m * l) = 1 := by
    have e : (((q : ℤ) ^ m) ^ l ^ 1 - 1 ^ l ^ 1 : ℤ) = ((q : ℤ) ^ (m * l) - 1) := by simp [pow_mul]
    rw [e, show ((l : ℤ) ^ (1 + 1)) = ((l ^ 2 : ℕ) : ℤ) by push_cast; rfl] at dv2
    have e2 := (CharP.intCast_eq_zero_iff (ZMod (l ^ 2)) (l ^ 2) _).2 dv2
    push_cast at e2
    exact sub_eq_zero.1 e2
  have lodd : Odd l := hl.odd_of_ne_two fun e => hl2 (by rw [e])
  exact Odd.of_dvd_nat (modd.mul lodd) (orderOf_dvd_of_pow_eq_one q2)

end TotallyRealModularity.TwoPowerRootsOfUnity
end
end

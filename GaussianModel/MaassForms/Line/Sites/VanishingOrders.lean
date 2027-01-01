import GaussianModel.MaassForms.Line.Sites.Equidistribution
import GaussianModel.MaassForms.Line.PoleFrames

noncomputable section
namespace Maass.Line
open Adelic Filter Topology Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime] {r R : ℤ} {a b c : Fin 2 → ℚ} {N : ℕ} {D D' : Div ℓ} {n n' : (Fin 2 → ℚ) →₀ ℕ}

namespace Quadratic
variable {E : Type} [NormedField E] [CharZero E] (F : Quadratic ℓ E)

@[simp] theorem zeros_zero : F.zeros 0 = 1 := by simp [zeros]
@[simp] theorem zeros_single (a j) : F.zeros (.single a j) = (X - C (F.pos a)) ^ j := by simp [zeros]
theorem zeros_add (n n') : F.zeros (n + n') = F.zeros n * F.zeros n' := Finsupp.prod_add_index' (by simp) (by simp [pow_add])

theorem monic_zeros (n) : (F.zeros n).Monic := monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
@[simp] theorem zeros_ne_zero (n) : F.zeros n ≠ 0 := (F.monic_zeros n).ne_zero

@[simp] theorem natDegree_zeros (n) : (F.zeros n).natDegree = n.degree := by
  induction n using Finsupp.induction_linear <;> simp [zeros_add, natDegree_mul, *]

@[simp] theorem rootMultiplicity_zeros (n a) : (F.zeros n).rootMultiplicity (F.pos a) = n a := by
  induction n using Finsupp.induction_linear with
  | zero => simp
  | add => simp [zeros_add, rootMultiplicity_mul, *]
  | single b j =>
    obtain rfl | h := eq_or_ne a b
    · simp [rootMultiplicity_X_sub_C_pow]
    · simp [h, sub_eq_zero, F.pos_injective.eq_iff]

theorem eval_zeros (n) (x : E) : (F.zeros n).eval x = n.prod fun a j => (x - F.pos a) ^ j := by simp [zeros, Finsupp.prod, eval_prod]

end Quadratic

open Classical in
theorem orders_apply : orders r N D a = if a ∈ disc ℓ r then ⌊D (addr ℓ a) * N⌋₊ else 0 := by
  rw [orders, dite_eq_left]; · rfl
  refine (finite_sites (hasCompactSupport_div D) r 0).subset fun a m => ?_
  obtain ⟨d, z⟩ := ite_ne_right_iff.1 m
  exact ⟨d, subset_tsupport D fun e => z (by rw [zero_add] at e; simp [e])⟩

theorem orders_of_mem (h : a ∈ disc ℓ r) : orders r N D a = ⌊D (addr ℓ a) * N⌋₊ := by simp [orders_apply, h]

theorem of_orders_ne_zero (h : orders r N D a ≠ 0) : a ∈ disc ℓ r ∧ 0 < D (addr ℓ a) := by
  classical
  rw [orders_apply, ite_ne_right_iff] at h
  exact ⟨h.1, Divisor.apply_pos.2 fun e => h.2 (by simp [e])⟩

theorem orders_le : (orders r N D a : ℝ) ≤ D (addr ℓ a) * N := by
  have := mul_nonneg (D.nonneg (addr ℓ a)) N.cast_nonneg
  rw [orders_apply]; split; exacts [Nat.floor_le this, by simpa]

theorem exists_orders_le (D : Div ℓ) : ∃ C : ℕ, ∀ r N (g : Shift ℓ) a, orders r N (g • D) a ≤ C * N := by
  obtain ⟨c, h⟩ := D.exists_apply_le
  exact ⟨⌈c⌉₊, fun r N g a => Nat.cast_le.1 (orders_le.trans (by grw [Divisor.translate_apply, h, Nat.cast_mul, ← Nat.le_ceil]))⟩

@[simp] theorem orders_zero : orders r N (0 : Div ℓ) = 0 := by ext; simp [orders_apply]

@[gcongr] theorem orders_mono (l : r ≤ R) (h : D ≤ D') : orders r N D ≤ orders R N D' := fun a => by
  rw [orders_apply]; split
  · rw [orders_of_mem (disc_mono l ‹_›)]; gcongr; exact h _
  · exact zero_le

open Classical in
theorem filter_orders (l : r ≤ R) (h : c ∈ disc ℓ R) :
    ((orders R N D).filter (· - c ∈ disc ℓ r)).equivMapDomain (.subRight c) = orders r N (shift (-addr ℓ c) • D) := by
  ext a; by_cases m : a ∈ disc ℓ r
  · simp [orders_apply, m, add_mem h (disc_mono l m), add_comm a]
  · simp [orders_apply, m]

theorem exists_degree_orders (D : Div ℓ) {ε : ℝ} (h : 0 < ε) : ∃ n : ℕ, ∀ r : ℤ, n ≤ r → ∀ N ≥ n, ∀ g : Shift ℓ,
    |((orders r N (g • D)).degree : ℕ) / ((ℓ : ℝ) ^ (2 * r) * N) - D.mass| ≤ ε := by
  have k := hasCompactSupport_div D
  obtain ⟨C, c⟩ := exists_card_sites_le k
  obtain ⟨R, s⟩ := eventually_atTop.1 (eventually_sum_sites (continuous_div D) k (half_pos h))
  obtain ⟨n, l⟩ := exists_nat_ge (C / (ε / 2))
  refine ⟨R.toNat + n + 1, fun r x N y => shift.surjective.forall.2 fun u => ?_⟩
  have s := s r (by omega) (-u)
  rw [sum_sites_eq (u := -u) k fun _ z => subset_tsupport D z, ← mass_div] at s
  set S := (finite_sites k r (-u)).toFinset
  have c := c r (-u) 0 S (by simp [S])
  have e : (orders r N (shift u • D)).degree = ∑ a ∈ S, ⌊D (-u + addr ℓ a) * N⌋₊ := by
    refine (Finsupp.sum_of_support_subset (s := S) _ (fun a m => ?_) (fun _ j => j) (by simp)).trans (Finset.sum_congr rfl fun a m => ?_)
    · exact (Set.Finite.mem_toFinset _).2 ((of_orders_ne_zero (Finsupp.mem_support_iff.1 m)).imp_right fun p => subset_tsupport D p.ne')
    · exact orders_of_mem ((Set.Finite.mem_toFinset _).1 m).1
  have p : 0 < N := by omega
  have q := prime_pos (ℓ := ℓ)
  refine (abs_sub_le ..).trans ((add_le_add ?_ s).trans (add_halves ε).le)
  rw [e, ← mul_div_mul_right (∑ a ∈ S, D _) _ (Nat.cast_ne_zero.2 p.ne'), ← sub_div, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, abs_div,
    abs_of_pos (a := _ * _) (by positivity), div_le_iff₀ (by positivity)]
  grw [Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ 1 fun a _ => Nat.abs_floor_sub_le (mul_nonneg (D.nonneg _) N.cast_nonneg), nsmul_one, c]
  rw [div_le_iff₀' (half_pos h)] at l
  grw [Nat.cast_mul, l, Nat.cast_pow, ← zpow_natCast, show n ≤ N by omega, mul_right_comm, show ((2 * r.toNat : ℕ) : ℤ) = 2 * r by omega, mul_assoc]

open Classical in
theorem exists_degree_filter_orders (D : Div ℓ) {ε : ℝ} (h : 0 < ε) : ∃ n : ℕ, ∀ j ≥ n, ∀ N ≥ n, ∀ r : ℤ, j ≤ r → ∀ g : Shift ℓ, ∀ c ∈ disc ℓ r,
    |(((orders r N (g • D)).filter (· - c ∈ disc ℓ j)).degree : ℕ) / ((ℓ : ℝ) ^ (2 * j) * N) - D.mass| ≤ ε := by
  refine (exists_degree_orders D h).imp fun n h j x N y r l g c m => ?_
  have := h j (by omega) N y (shift (-addr ℓ c) * g)
  rwa [mul_smul, ← filter_orders l m, Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_mapDomain] at this

end Maass.Line

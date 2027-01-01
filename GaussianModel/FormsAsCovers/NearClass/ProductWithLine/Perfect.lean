import GaussianModel.AllRanks.Variety.Product

noncomputable section

namespace FormsAsCovers.Near.Line
open Grand Grand.Variety GaussianFoundations.Laurent QuaternionForms Set Filter Topology
open Toric (lin)
open scoped Pointwise
variable {K F : Type} [OpField K] [OpField F] [Consts K F] {Λ : ℝ} {a b : ℚ}

variable (K F) in
structure Variable where
  x : AddChar ℚ F
  fixed (g : 𝔖) (φ) : g • x φ = x φ
  free (S : Finset ℚ) (y : F) : .ofReal S.card ≤ Rk (.span Kᵐᵒᵖ (x '' S)) (ideal K y) + S.card * .ofReal ‖y‖

def order : Val ℚ := (Rat.castHom ℝ).toAddMonoidHom

@[simp] theorem order_apply : order a = a := rfl

def steps (n : ℕ) (m k : ℤ) : Finset ℚ := (Finset.Icc m k).image fun j : ℤ => (j / n : ℚ)

theorem mem_steps {n m k} : a ∈ (steps n m k : Set ℚ) ↔ ∃ j : ℤ, (m ≤ j ∧ j ≤ k) ∧ j / n = a := by simp [steps]

theorem eventually_grid (φ : ℚ) : ∀ᶠ i : ℕ in late, ∃ j : ℤ, j / i.factorial = φ := Nat.hyperfilter_le_atTop <| (eventually_ge_atTop φ.den).mono fun i l =>
  let ⟨c, e⟩ := Nat.dvd_factorial φ.den_pos l
  ⟨φ.num * c, (div_eq_iff (by positivity)).2 (by simp [e, ← mul_assoc])⟩

namespace Variable
variable (V : Variable K F)

theorem excess_eq (S : Finset ℚ) (p : 0 < Λ) : excess K Λ (V.x '' S) ∅ = min 1 (S.card / Λ) := by
  refine le_antisymm (le_min excess_le_one ((excess_le (y := 0) (r := S.card / Λ) (by positivity) ?_).trans (by simp))) (le_excess fun y r z l => ?_)
  · rw [mul_div_cancel₀ _ p.ne', ENNReal.ofReal_natCast]
    generalize _ ⊔ ideal K (0 : F) = Y
    induction S using Finset.induction with
    | empty => simp
    | insert a S n ih =>
      rw [Finset.coe_insert, image_insert_eq, Submodule.span_insert, Finset.card_insert_of_notMem n, Nat.cast_succ, add_comm]
      exact (Rk.sup_le_add ..).trans (add_le_add ((Rk_span_le_norm (a := (1 : K)) (by simp)).trans (ENNReal.ofReal_le_one.2 (rank_le_one _))) ih)
  have := (V.free S y).trans (add_le_add (le_of_eq_of_le (by simp) l) le_rfl)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  have o := rank_le_one y
  have n := norm_nonneg y
  obtain k | k := le_total Λ S.card
  · exact min_le_of_left_le (le_of_mul_le_mul_left (by nlinarith) p)
  · exact min_le_of_right_le ((div_le_iff₀ p).2 (by nlinarith))

theorem excess_steps {n m k} (z : 0 < n) (l : m ≤ k) (p : 0 < Λ) : excess K Λ (V.x '' steps n m k) ∅ = min 1 ((k + 1 - m) / Λ) := by
  rw [V.excess_eq _ p, steps, Finset.card_image_of_injective _ fun _ _ => by simp [z.ne']]
  congr 2; exact_mod_cast Int.card_Icc_of_le m k (by omega)

theorem exists_ray {n m : ℕ} (z : 0 < n) (pos : 0 < m) {δ : ℝ} (p : 0 < δ) : ∃ R : Ray K F 2 m δ, R.prod ⊆ V.x '' steps n 0 (2 * m) := by
  let b (q : ℕ × ℕ) : ℕ := if q.2 < 2 ^ q.1 then m / 4 ^ q.1 else 0
  refine ⟨⟨fun q => V.x '' steps n 0 (b q), fun q => ⟨0, mem_steps.2 ⟨0, by simp⟩, by simp⟩, fun _ => toFinite _, ((finite_Iic m).prod (finite_Iic m)).subset fun q h => ?_,
    ?_, fun {l k} h => ?_⟩, ?_⟩
  · have : b q ≠ 0 := fun e => h (by simp [e, steps, ← singleton_one])
    have x := q.1.lt_two_pow_self
    have y : 2 ^ q.1 ≤ 4 ^ q.1 := by gcongr; simp
    simp [b] at this
    exact ⟨show q.1 ≤ m by omega, show q.2 ≤ m by omega⟩
  · rintro _ _ - _ ⟨a, -, rfl⟩ _ -; exact .of_fixed (V.fixed · a)
  · rw [V.excess_steps z (by positivity) (by positivity), min_eq_left]
    · exact sub_le_self _ (by positivity)
    rw [one_le_div (by positivity), div_le_iff₀' (by positivity), pow_mul, show b (l, k) = m / 4 ^ l by simp [b, h], Int.cast_natCast]
    norm_num; exact_mod_cast (Nat.lt_mul_div_succ m (by positivity)).le
  rintro s ⟨L, nodup, h⟩
  obtain ⟨j, l, rfl⟩ : ∃ j : ℤ, (0 ≤ j ∧ j ≤ ((L.map b).sum : ℕ)) ∧ V.x (j / n) = s := by
    clear nodup
    induction L generalizing s with
    | nil => exact ⟨0, by simpa [eq_comm] using h⟩
    | cons q L ih =>
      rw [List.map_cons, List.prod_cons] at h
      obtain ⟨_, ⟨_, k, rfl⟩, s, h, rfl⟩ := h
      obtain ⟨⟨i, x, rfl⟩, j, y, rfl⟩ := And.intro (mem_steps.1 k) (ih h)
      exact ⟨i + j, by rw [List.map_cons, List.sum_cons]; omega, by simp [add_div, AddChar.map_add_eq_mul]⟩
  suffices ((L.map b).sum : ℕ) ≤ (2 * m : ℝ) from ⟨_, mem_steps.2 ⟨j, ⟨l.1, l.2.trans (mod_cast this)⟩, rfl⟩, rfl⟩
  grw [← List.sum_toFinset b nodup, Finset.sum_le_sum_of_subset Finset.subset_product, Finset.sum_product, Nat.cast_sum]
  refine (Finset.sum_le_sum fun l _ => ?_).trans (sum_le_hasSum _ (fun _ _ => by positivity) (hasSum_geometric_two.mul_right (m : ℝ)))
  dsimp only [b]
  grw [← Finset.sum_filter, Finset.sum_le_sum_of_subset (t := .range (2 ^ l)) fun _ m => Finset.mem_range.2 (Finset.mem_filter.1 m).2,
    Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.cast_mul, Nat.cast_div_le]
  push_cast
  rw [mul_div_left_comm, ← div_pow, mul_comm]; norm_num

variable [HasPoints K F]

end Variable

end FormsAsCovers.Near.Line

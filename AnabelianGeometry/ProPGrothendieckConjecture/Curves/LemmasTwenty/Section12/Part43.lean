import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
theorem nonarchimedean_add_pow_prime_pow_sub_le {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) {p : ℕ} (hp : p.Prime) (k : ℕ) {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) : v ((a + b) ^ p ^ k - a ^ p ^ k - b ^ p ^ k) ≤ v p := by
  let O : Subring F :=
    { carrier := {a | v a ≤ 1}
      mul_mem' := fun x y => (v.map_mul _ _).trans_le (mul_le_one₀ x (v.nonneg _) y)
      one_mem' := v.map_one.le
      add_mem' := fun x y => (na _ _).trans (max_le x y)
      zero_mem' := v.map_zero.trans_le zero_le_one
      neg_mem' := fun x => (v.map_neg _).trans_le x }
  obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq hp (⟨a, ha⟩ : O) ⟨b, hb⟩ k
  replace e : (a + b) ^ p ^ k = a ^ p ^ k + b ^ p ^ k + p * a * b * r := by simpa using congrArg Subtype.val e
  rw [show (a + b) ^ p ^ k - a ^ p ^ k - b ^ p ^ k = p * (a * b * r) by rw [e]; ring, v.map_mul]
  exact mul_le_of_le_one_right (v.nonneg _) (O.mul_mem (O.mul_mem ha hb) r.2)
theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₇ {F : Type} [Field F] (V : ValuationSubring F) {a : F} : V.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ V := by
  rw [← V.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv_iff₀, zero_lt_iff, V.valuation.ne_zero_iff]
  by_cases o : a = 0 <;> simp [o]
end ProPGrothendieck.CurveTowers.T.L

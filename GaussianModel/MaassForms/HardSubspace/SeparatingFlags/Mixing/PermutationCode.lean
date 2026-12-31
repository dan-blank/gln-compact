import GaussianModel.MaassForms.HardSubspace.Permutations.PermutationCode

namespace Maass.HardSubspace₂.SeparatingFlags₂.Mixing
open Finset Equiv Function
open scoped BigOperators
variable {α ι Λ : Type} [Fintype α] [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

theorem card_agree_le {q : ℝ} (l : 1 ≤ q) (e : Fintype.card Λ = q ^ 2) (v : ι → Λ) :
    #{u | 2 * hammingDist v u ≤ Fintype.card ι} ≤ (2 * q) ^ Fintype.card ι := calc
  _ ≤ ∑ u : ι → Λ, ∏ i, q / if v i ≠ u i then q ^ 2 else 1 := by
    rw [natCast_card_filter]; gcongr with u
    rw [prod_div_distrib, ← prod_filter, prod_const, prod_const, ← pow_mul]
    split_ifs with h; exacts [(one_le_div (by positivity)).2 (pow_le_pow_right₀ l h), by positivity]
  _ ≤ ∏ i, ∑ b, ((if v i = b then q else 0) + q / q ^ 2) := by
    rw [Fintype.prod_sum]; gcongr with u _ i; by_cases h : v i = u i <;> simp [h]; positivity
  _ = _ := by simp [sum_add_distrib, e]; congr 1; field_simp; ring

theorem exists_perms {r n : ℕ} (l : 3 ≤ n) (e : Fintype.card Λ = 2 ^ (4 * n)) (h : Fintype.card α ≤ 2 ^ (n * Fintype.card (Fin r × Λ))) :
    ∃ π : α → Perm (Fin r × Λ), (∀ a i, (π a i).1 = i.1) ∧ Pairwise fun a b => Fintype.card (Fin r × Λ) < 2 * hammingDist (π a ·) (π b ·) := by
  let w (v : Fin r → Perm Λ) (i : Fin r × Λ) := v i.1 i.2
  have ⟨f, p⟩ := Permutations.exists_greedy (α := α) (fun u v => 2 * hammingDist (w u) (w v) ≤ Fintype.card (Fin r × Λ))
    (by simp [hammingDist_comm]) (d := (2 * (2 ^ n) ^ 2) ^ Fintype.card (Fin r × Λ)) (by positivity)
    (fun v => le_trans (Nat.cast_le.2 <| card_le_card_of_injOn w (by simp [Set.MapsTo]) fun _ _ _ _ h => by ext i j; exact congrFun h (i, j))
      (card_agree_le (by bound) (by rw [e]; push_cast; ring) (w v))) <| by
    have : (Fintype.card Λ / Real.exp 1) ^ Fintype.card Λ ≤ (Fintype.card Λ).factorial := by
      rw [div_pow, Real.exp_one_pow, div_le_comm₀ (by positivity) (by positivity)]; exact Real.pow_div_factorial_le_exp _ (by positivity) _
    grw [h, Fintype.card_pi_const, Fintype.card_perm]; push_cast
    grw [← this, ← pow_mul _ _ r, mul_comm _ r, pow_mul, ← mul_pow, Fintype.card_prod, Fintype.card_fin]; gcongr
    have : (2 : ℝ) ^ 3 ≤ 2 ^ n := by gcongr; simp
    rw [le_div_iff₀ (by positivity), e, pow_mul']; push_cast
    linarith [mul_le_mul_of_nonneg_left (show 2 * Real.exp 1 ≤ 2 ^ n by linarith [Real.exp_one_lt_d9]) (by positivity : (0 : ℝ) ≤ (2 ^ n) ^ 3)]
  exact ⟨fun a => prodCongrRight (f a), fun _ _ => rfl, fun a b n => by simpa [hammingDist, prodCongrRight] using p n⟩

variable {h : ℕ} [NeZero h]

noncomputable def centred (ω : ι → Fin h) (i : ι) : ℝ := (if ω i = 0 then 1 else 0) - 1 / h

end Maass.HardSubspace₂.SeparatingFlags₂.Mixing

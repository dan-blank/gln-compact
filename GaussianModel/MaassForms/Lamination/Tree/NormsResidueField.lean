import Mathlib
noncomputable section
namespace Maass.Lamination
open IsUltrametricDist Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime] {x y z : ℂ_[ℓ]} {r : ℝ}

theorem one_lt_ell : (1 : ℝ) < ℓ := Nat.one_lt_cast.2 (Fact.out : ℓ.Prime).one_lt
theorem ell_pos : (0 : ℝ) < ℓ := one_pos.trans one_lt_ell
theorem norm_algebraMap_padic (q : ℚ_[ℓ]) : ‖algebraMap ℚ_[ℓ] ℂ_[ℓ] q‖ = ‖q‖ := norm_algebraMap' _ q
theorem norm_ratCast (q : ℚ) : ‖(q : ℂ_[ℓ])‖ = ‖(q : ℚ_[ℓ])‖ := by rw [← norm_algebraMap_padic, map_ratCast]
theorem norm_ell : ‖(ℓ : ℂ_[ℓ])‖ = (ℓ : ℝ)⁻¹ := by rw [← Padic.norm_p, ← norm_algebraMap_padic, map_natCast]

namespace Tree

theorem add_le (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x + y‖ ≤ r := (norm_add_le_max x y).trans (max_le a b)
theorem sub_le (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := sub_eq_add_neg x y ▸ add_le a (by rwa [norm_neg])
theorem add_lt (a : ‖x‖ < r) (b : ‖y‖ < r) : ‖x + y‖ < r := (norm_add_le_max x y).trans_lt (max_lt a b)
theorem add_eq (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := (norm_add_eq_max_of_norm_ne_norm h.ne').trans (max_eq_left h.le)
theorem sub_eq (h : ‖y‖ < ‖x‖) : ‖x - y‖ = ‖x‖ := sub_eq_add_neg x y ▸ add_eq (by rwa [norm_neg])
theorem norm_eq (h : ‖y - x‖ < ‖x‖) : ‖y‖ = ‖x‖ := by simpa using add_eq h

theorem exists_zpow {q : ℚ} (h : (q : ℂ_[ℓ]) ≠ 0) : ∃ n : ℤ, ‖(q : ℂ_[ℓ])‖ = ℓ ^ n :=
  ⟨_, (norm_ratCast q).trans (Padic.norm_eq_zpow_neg_valuation (by simpa using h))⟩

theorem discrete {a b : ℚ} (h : ‖(a : ℂ_[ℓ])‖ < ‖(b : ℂ_[ℓ])‖) : ℓ * ‖(a : ℂ_[ℓ])‖ ≤ ‖(b : ℂ_[ℓ])‖ := by
  obtain e | e := eq_or_ne (a : ℂ_[ℓ]) 0
  · simp [e]
  obtain ⟨m, e⟩ := exists_zpow e
  obtain ⟨n, f⟩ := exists_zpow (norm_pos_iff.1 ((norm_nonneg _).trans_lt h))
  rw [e, f] at h ⊢
  rw [← zpow_one_add₀ ell_pos.ne']
  exact zpow_le_zpow_right₀ one_lt_ell.le (by have := (zpow_lt_zpow_iff_right₀ one_lt_ell).1 h; omega)

theorem ell_le {q : ℚ} (h : 1 < ‖(q : ℂ_[ℓ])‖) : ℓ ≤ ‖(q : ℂ_[ℓ])‖ := by simpa using discrete (ℓ := ℓ) (a := 1) (b := q) (by simpa)

theorem exists_digit {q : ℚ} (h : ‖(q : ℂ_[ℓ])‖ ≤ 1) : ∃ j : Fin ℓ, ℓ * ‖(q - j : ℂ_[ℓ])‖ ≤ 1 := by
  obtain ⟨n, l, m⟩ := PadicInt.exists_mem_range (⟨q, norm_ratCast (ℓ := ℓ) q ▸ h⟩ : ℤ_[ℓ])
  have k : ‖(q - n : ℚ_[ℓ])‖ < 1 := PadicInt.mem_nonunits.1 m
  exact ⟨⟨n, l⟩, by simpa using discrete (ℓ := ℓ) (a := q - n) (b := 1) (by rw [norm_ratCast]; push_cast; rwa [norm_one])⟩

theorem norm_digit_sub {i j : Fin ℓ} (h : i ≠ j) : ‖(i - j : ℂ_[ℓ])‖ = 1 := by
  refine (sub_le (norm_natCast_le_one _ _) (norm_natCast_le_one _ _)).eq_of_not_lt fun l => h ?_
  have : ‖((i - j : ℤ) : ℚ_[ℓ])‖ < 1 := by rwa [← norm_algebraMap_padic, map_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  exact Fin.ext ((Nat.modEq_of_dvd (Padic.norm_intCast_lt_one_iff.1 this)).eq_of_lt_of_lt j.2 i.2).symm

theorem norm_prod_eq_one {ι} {s : Finset ι} {f : ι → ℂ_[ℓ]} (h : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∏ i ∈ s, f i‖ = 1 ↔ ∀ i ∈ s, ‖f i‖ = 1 := by
  have := Finset.prod_eq_one_iff_of_le_one (s := s) (f := (‖f ·‖₊)) h
  simpa [← NNReal.coe_inj] using this

theorem exists_far (S : Finset ℂ_[ℓ]) : ∃ z, ‖z‖ ≤ 1 ∧ ∀ x ∈ S, 1 ≤ ‖z - x‖ := by
  classical
  let T := (insert 0 S).filter (‖·‖ ≤ 1)
  have n : T.Nonempty := ⟨0, by simp [T]⟩
  have b {x} (m : x ∈ T) : ‖x‖ ≤ 1 := (Finset.mem_filter.1 m).2
  obtain ⟨z, e⟩ := IsAlgClosed.exists_root (∏ x ∈ T, (X - C x) - C 1) (natDegree_pos_iff_degree_pos.1 (by
    rw [natDegree_sub_C, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simpa)).ne'
  replace e : ‖∏ x ∈ T, (z - x)‖ = 1 := by rw [show ∏ x ∈ T, (z - x) = 1 by simpa [eval_prod, sub_eq_zero] using e, norm_one]
  have l : ‖z‖ ≤ 1 := le_of_not_gt fun l => by
    rw [norm_prod, Finset.prod_eq_pow_card fun x m => sub_eq ((b m).trans_lt l)] at e
    exact (one_lt_pow₀ l n.card_ne_zero).ne' e
  refine ⟨z, l, fun x m => (le_or_gt ‖x‖ 1).elim (fun k => ?_) fun k => ?_⟩
  · exact ((norm_prod_eq_one fun x m => sub_le l (b m)).1 e x (by simp [T, m, k])).ge
  · rw [norm_sub_rev, sub_eq (l.trans_lt k)]; exact k.le

end Tree
end Maass.Lamination

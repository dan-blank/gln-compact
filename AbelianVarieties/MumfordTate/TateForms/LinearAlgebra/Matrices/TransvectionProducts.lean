import AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.Defs02

open Matrix

namespace MumfordTateTateForms

variable {n : ℕ} {S S' J : Type} [CommRing S] [CommRing S'] [Fintype J] (j : J → ℕ)

section lmP2_diag
variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]

theorem lmP2_h_eq (i k : ι) (hik : i ≠ k) (c : F) (hc : c ≠ 0) :
    diagonal (Function.update (Function.update (1 : ι → F) i c) k c⁻¹) =
      transvection i k c * (transvection k i (-c⁻¹) * (transvection i k c *
        (transvection i k (-1) * (transvection k i 1 * transvection i k (-1))))) := by
  have hki : k ≠ i := Ne.symm hik
  ext r r'
  by_cases hri : r = i
  · subst hri
    simp only [transvection_mul_apply_same, transvection_mul_apply_of_ne, hki, hik, ne_eq,
      not_false_eq_true]
    by_cases h1 : r' = r
    · subst h1
      simp [transvection, Matrix.single_apply, Matrix.one_apply, hik, hki, Function.update_apply, hc]
      try field_simp
      try ring_nf
      try simp
    · by_cases h2 : r' = k
      · subst h2
        simp [transvection, Matrix.single_apply, Matrix.one_apply, hik, hki, Function.update_apply, hc]
      · simp [transvection, Matrix.single_apply, Matrix.one_apply, hik, hki, Function.update_apply,
          h1, h2, Ne.symm h1, Ne.symm h2]
  · by_cases hrk : r = k
    · subst hrk
      simp only [transvection_mul_apply_same, transvection_mul_apply_of_ne, hri, hik, hki,
        Ne.symm hri, ne_eq, not_false_eq_true]
      by_cases h1 : r' = i
      · subst h1
        simp [transvection, Matrix.single_apply, Matrix.one_apply, hik, hki, Function.update_apply, hc]
      · by_cases h2 : r' = r
        · subst h2
          simp [transvection, Matrix.single_apply, Matrix.one_apply, hik, hki, Function.update_apply, hc]
          try field_simp
          try ring_nf
          try simp
        · simp [transvection, Matrix.single_apply, Matrix.one_apply, hik, hki, Function.update_apply,
            h1, h2, Ne.symm h1, Ne.symm h2]
    · simp only [transvection_mul_apply_of_ne, hri, hrk, ne_eq, not_false_eq_true]
      simp [transvection, Matrix.single_apply, Matrix.one_apply, diagonal_apply, Function.update_apply,
        hri, hrk, Ne.symm hri, Ne.symm hrk]

theorem lmP2_diag (Q : Matrix ι ι F → Prop) (h1 : Q 1) (hm : ∀ a b, Q a → Q b → Q (a * b))
    (ht : ∀ i k : ι, i ≠ k → ∀ c, Q (transvection i k c)) (hQ : ∀ a, Q a → a.det = 1)
    (D : ι → F) (hD : (diagonal D).det = 1) : Q (diagonal D) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨k0⟩⟩
  · have : diagonal D = 1 := Subsingleton.elim _ _
    rw [this]; exact h1
  have hnz : ∀ D : ι → F, (diagonal D).det = 1 → ∀ x, D x ≠ 0 := by
    intro D hD x hx
    rw [det_diagonal, Finset.prod_eq_zero (Finset.mem_univ x) hx] at hD
    exact zero_ne_one hD
  suffices H : ∀ s : Finset ι, ∀ D : ι → F, (diagonal D).det = 1 →
      (∀ x, x ∉ s → x ≠ k0 → D x = 1) → Q (diagonal D) from
    H Finset.univ D hD (fun x hx => absurd (Finset.mem_univ x) hx)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro D hD hs
    have hk : D k0 = 1 := by
      rw [det_diagonal, Finset.prod_eq_single k0 (fun x _ hx => hs x (Finset.notMem_empty x) hx)
        (fun h => absurd (Finset.mem_univ k0) h)] at hD
      exact hD
    have : D = fun _ => 1 := by
      funext x
      by_cases hx : x = k0
      · rw [hx, hk]
      · exact hs x (Finset.notMem_empty x) hx
    rw [this, diagonal_one]
    exact h1
  | insert i s hi ih =>
    intro D hD hs
    by_cases hik : i = k0
    · refine ih D hD fun x hx hxk => hs x ?_ hxk
      rw [Finset.mem_insert, not_or]
      exact ⟨fun e => hxk (e.trans hik), hx⟩
    · have hDi := hnz D hD i
      have hsplit : diagonal D = diagonal (Function.update (Function.update D i 1) k0 (D k0 * D i)) *
          diagonal (Function.update (Function.update (1 : ι → F) i (D i)) k0 (D i)⁻¹) := by
        rw [diagonal_mul_diagonal]
        congr 1
        funext x
        by_cases hx0 : x = k0
        · subst hx0
          simp [Function.update_apply, hDi]
        · by_cases hxi : x = i
          · subst hxi
            simp [Function.update_apply, hx0]
          · simp [Function.update_apply, hx0, hxi]
      have hQH : Q (diagonal (Function.update (Function.update (1 : ι → F) i (D i)) k0 (D i)⁻¹)) := by
        rw [lmP2_h_eq i k0 hik (D i) hDi]
        exact hm _ _ (ht _ _ hik _) (hm _ _ (ht _ _ (Ne.symm hik) _) (hm _ _ (ht _ _ hik _)
          (hm _ _ (ht _ _ hik _) (hm _ _ (ht _ _ (Ne.symm hik) _) (ht _ _ hik _)))))
      rw [hsplit]
      refine hm _ _ (ih _ ?_ ?_) hQH
      · have hdH := hQ _ hQH
        rw [hsplit, det_mul, hdH, mul_one] at hD
        exact hD
      · intro x hx hxk
        by_cases hxi : x = i
        · subst hxi
          simp [Function.update_apply, hxk]
        · simp only [Function.update_apply, hxk, hxi, if_false]
          exact hs x (by rw [Finset.mem_insert, not_or]; exact ⟨hxi, hx⟩) hxk

end lmP2_diag

end MumfordTateTateForms

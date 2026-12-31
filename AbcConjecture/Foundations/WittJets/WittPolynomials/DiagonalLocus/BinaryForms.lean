module
public import Mathlib

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.DiagonalLocus
open MvPolynomial

variable {K : Type} [Field K]

theorem split_form {n : ℕ} {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous n) :
    ∃ (c : K) (r : MvPolynomial (Fin 2) K), r.IsHomogeneous (n - 1) ∧ (n = 0 → r = 0) ∧
      F = C c * X 0 ^ n + X 1 * r := by
  have key : ∀ s : Finset (Fin 2 →₀ ℕ), (∀ d ∈ s, d.degree = n) →
      ∃ (c : K) (r : MvPolynomial (Fin 2) K), r.IsHomogeneous (n - 1) ∧ (n = 0 → r = 0) ∧
        ∑ d ∈ s, monomial d (F.coeff d) = C c * X 0 ^ n + X 1 * r := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨0, 0, isHomogeneous_zero _ _ _, fun _ => rfl, by simp⟩
    | insert d s hd ih =>
      intro hs
      obtain ⟨c, r, hr, hr0, e⟩ := ih fun d' hd' => hs d' (Finset.mem_insert_of_mem hd')
      have hdn : d 0 + d 1 = n := by
        have := hs d (Finset.mem_insert_self _ _)
        rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at this
      have hm : ∀ a : K, monomial d a = C a * X 0 ^ d 0 * X 1 ^ d 1 := fun a => by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, mul_assoc]
      rw [Finset.sum_insert hd, e, hm]
      rcases Nat.eq_zero_or_eq_succ_pred (d 1) with h1 | h1
      · refine ⟨F.coeff d + c, r, hr, hr0, ?_⟩
        rw [h1, add_zero] at hdn
        rw [h1, hdn, map_add]; ring
      · obtain ⟨k, hk⟩ : ∃ k, d 1 = k + 1 := ⟨_, h1⟩
        refine ⟨c, C (F.coeff d) * X 0 ^ d 0 * X 1 ^ k + r, IsHomogeneous.add ?_ hr, fun h => by omega, ?_⟩
        · have := ((isHomogeneous_C (Fin 2) (F.coeff d)).mul (isHomogeneous_X_pow (0 : Fin 2) (d 0))).mul
            (isHomogeneous_X_pow (1 : Fin 2) k)
          convert this using 1
          omega
        · rw [hk]; ring
  obtain ⟨c, r, hr, hr0, e⟩ := key F.support fun d hd => by
    rw [Finsupp.degree_eq_weight_one]
    exact hF (mem_support_iff.1 hd)
  exact ⟨c, r, hr, hr0, by rw [← e]; exact F.as_sum⟩

theorem forms_coprime {d N : ℕ} {a : K} (ha : a ≠ 0) {s F : MvPolynomial (Fin 2) K} (hs : s.IsHomogeneous (d - 1))
    (hs0 : d = 0 → s = 0) (hF : F.IsHomogeneous N) (k : ℕ) (hk : d + k ≤ N) :
    ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous (N - d) ∧ q₂.IsHomogeneous (N - k) ∧
      F = (C a * X 0 ^ d + X 1 * s) * q₁ + X 1 ^ k * q₂ := by
  induction k with
  | zero => exact ⟨0, F, isHomogeneous_zero _ _ _, hF, by simp⟩
  | succ k ih =>
    obtain ⟨q₁, q₂, h₁, h₂, e⟩ := ih (by omega)
    obtain ⟨c, r, hr, -, e₂⟩ := split_form h₂
    obtain ⟨t, ht⟩ : ∃ t, N - k = t + d := ⟨N - k - d, by omega⟩
    have hX : (C (c / a) * X 0 ^ t : MvPolynomial (Fin 2) K).IsHomogeneous t := by
      simpa using (isHomogeneous_C (Fin 2) (c / a)).mul (isHomogeneous_X_pow (0 : Fin 2) t)
    refine ⟨q₁ + X 1 ^ k * (C (c / a) * X 0 ^ t), r - C (c / a) * X 0 ^ t * s, h₁.add ?_,
      IsHomogeneous.sub hr ?_, ?_⟩
    · convert (isHomogeneous_X_pow (1 : Fin 2) k).mul hX using 1
      omega
    · rcases Nat.eq_zero_or_pos d with hd | hd
      · rw [hs0 hd, mul_zero]; exact isHomogeneous_zero _ _ _
      · convert hX.mul hs using 1
        omega
    · have hc : (C c : MvPolynomial (Fin 2) K) = C a * C (c / a) := by
        rw [← map_mul, mul_div_cancel₀ _ ha]
      rw [e, e₂, hc, ht]; ring

theorem forms_X {δ M : ℕ} {h F : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hF : F.IsHomogeneous M) {G : ℕ} (hG : G ≤ M) :
    ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous M ∧ q₂.IsHomogeneous (M + δ - G) ∧
      X 1 ^ δ * F = h * q₁ + X 1 ^ G * q₂ := by
  induction δ generalizing h G with
  | zero =>
    obtain ⟨c, r, hr, hr0, e⟩ := split_form hh
    have hc : c ≠ 0 := by
      rintro rfl
      exact h0 (by rw [e, hr0 rfl]; simp)
    obtain ⟨q₁, q₂, h₁, h₂, e'⟩ := forms_coprime hc hr hr0 hF G (by omega)
    exact ⟨q₁, q₂, h₁, h₂, by rw [pow_zero, one_mul, e, ← e']⟩
  | succ δ ih =>
    have hXF := (isHomogeneous_X_pow (1 : Fin 2) (δ + 1)).mul hF
    obtain ⟨c, r, hr, hr0, e⟩ := split_form hh
    by_cases hc : c = 0
    · have er : h = X 1 * r := by rw [e, hc]; simp
      have hr' : r ≠ 0 := by
        rintro rfl
        exact h0 (by rw [er, mul_zero])
      rcases G with _ | G
      · exact ⟨0, X 1 ^ (δ + 1) * F, isHomogeneous_zero _ _ _, by simpa [add_comm] using hXF, by simp⟩
      · obtain ⟨q₁, q₂, h₁, h₂, e'⟩ := ih hr' hr (G := G) (by omega)
        refine ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, ?_⟩
        rw [er]
        linear_combination X 1 * e'
    · obtain ⟨q₁, q₂, h₁, h₂, e'⟩ := forms_coprime hc hr hr0 hXF G (by omega)
      exact ⟨q₁, q₂, by convert h₁ using 1; omega, by convert h₂ using 1; omega, by rw [e', ← e]⟩

end AbcFoundations.WittJets.WittPolynomials.DiagonalLocus

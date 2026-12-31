import ForMathlib.Compatibility02.Lemmas

open Set

section Grid

open MvPolynomial

variable {R ι κ : Type*} [CommRing R] [IsDomain R] {N : ℕ}

theorem MvPolynomial.exists_eval_add_natCast_ne_zero [Finite κ] {P : MvPolynomial κ R} (ne : P ≠ 0)
    (deg : P.totalDegree ≤ N) (inj : InjOn (Nat.cast : ℕ → R) (Iic N)) (x : κ → R) :
    ∃ n : κ → ℕ, (∀ j, n j ≤ N) ∧ eval (fun j ↦ x j + n j) P ≠ 0 := by
  classical
  contrapose! ne with vanish
  refine eq_zero_of_eval_zero_at_prod_finset P (fun j ↦ (Finset.Iic N).image fun n : ℕ ↦ x j + n)
    (fun j ↦ ?_) fun y hy ↦ ?_
  · rw [Finset.card_image_of_injOn (by simpa [InjOn] using inj), Nat.card_Iic]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree P j).trans deg)
  · choose n n_le eq using fun j ↦ Finset.mem_image.1 (hy j)
    exact _root_.funext eq ▸ vanish n fun j ↦ Finset.mem_Iic.1 (n_le j)

theorem Finset.exists_nat_sum_mul_ne_zero [CharZero R] [Fintype κ] (I : Finset ι) (w : ι → κ → R)
    (ne : ∀ i ∈ I, ∃ j, w i j ≠ 0) :
    ∃ n : κ → ℕ, (∀ j, n j ≤ I.card) ∧ ∀ i ∈ I, ∑ j, n j * w i j ≠ 0 := by
  classical
  have form_ne (i : ι) (hi : i ∈ I) : ∑ j, X j * C (w i j) ≠ 0 := fun zero ↦ by
    obtain ⟨j, hj⟩ := ne i hi
    exact hj (by simpa [Pi.single_apply] using congr(eval (Pi.single j 1) $zero))
  have linear (i : ι) (_ : i ∈ I) : (∑ j, X j * C (w i j)).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun j _ ↦ (totalDegree_mul _ _).trans (by simp)
  have degree_le : (∏ i ∈ I, ∑ j, X j * C (w i j)).totalDegree ≤ I.card := by
    grw [totalDegree_finsetProd, Finset.sum_le_card_nsmul _ _ _ linear, smul_eq_mul, mul_one]
  simpa [Finset.prod_eq_zero_iff] using exists_eval_add_natCast_ne_zero
    (Finset.prod_ne_zero_iff.2 form_ne) degree_le Nat.cast_injective.injOn 0

end Grid

section Small

variable {k V ι : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V] [Fintype ι]

theorem exists_sum_natCast_smul_notMem (f : ι → V) {s : Finset (Submodule k V)}
    (hs : ∀ W ∈ s, ∃ i, f i ∉ W) :
    ∃ c : ι → ℕ, (∀ i, c i ≤ s.card) ∧ ∀ W ∈ s, ∑ i, (c i : k) • f i ∉ W := by
  have exists_form (W) (hW : W ∈ s) : ∃ φ : V →ₗ[k] k, (∃ i, φ (f i) ≠ 0) ∧ W ≤ φ.ker := by
    obtain ⟨i, hi⟩ := hs W hW
    exact (W.exists_le_ker_of_notMem hi).imp fun φ hφ ↦ ⟨⟨i, hφ.1⟩, hφ.2⟩
  choose! φ ne le_ker using exists_form
  obtain ⟨c, c_le, hc⟩ := s.exists_nat_sum_mul_ne_zero (fun W i ↦ φ W (f i)) ne
  exact ⟨c, c_le, fun W hW mem ↦ hc W hW (by simpa using le_ker W hW mem)⟩

end Small

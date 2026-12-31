import AbelianVarieties.MumfordTate.TateForms.Statements.AbelianFamily.ArithmeticLemmas

noncomputable section
namespace MumfordTateTateForms.LG

theorem eulerProductNewtonIdentity_holds : EulerProductNewtonIdentity := by
  intro j V P
  let ψ : MvPolynomial V ℤ →+* MvPolynomial (V ⊕ Bool) ℤ := (MvPolynomial.rename Sum.inl).toRingHom
  let step : MvPolynomial (V ⊕ Bool) ℤ → MvPolynomial (V ⊕ Bool) ℤ :=
    fun g => g - MvPolynomial.X (Sum.inr false) * P.eval₂ ψ g
  refine ⟨step^[j] (MvPolynomial.X (Sum.inr true)), ?_⟩
  intro A _ 𝔪 w a o o' hPa hoa ho'
  let φ : MvPolynomial (V ⊕ Bool) ℤ →+* A := (MvPolynomial.aeval (Sum.elim w fun c => cond c o o')).toRingHom
  let R : Polynomial A := P.map (MvPolynomial.aeval w).toRingHom
  let g : A → A := fun y => y - o' * R.eval y
  have hφψ : φ.comp ψ = (MvPolynomial.aeval w).toRingHom := by
    refine RingHom.ext fun p => ?_
    simp [φ, ψ, MvPolynomial.aeval_rename]
  have hstep : ∀ h, φ (step h) = g (φ h) := by
    intro h
    have h1 : φ (P.eval₂ ψ h) = R.eval (φ h) := by
      rw [Polynomial.hom_eval₂, hφψ, Polynomial.eval_map]
    have h2 : φ (MvPolynomial.X (Sum.inr false)) = o' := by simp [φ]
    show φ (h - MvPolynomial.X (Sum.inr false) * P.eval₂ ψ h) = _
    rw [map_sub, map_mul, h1, h2]
  have key : ∀ k, φ (step^[k] (MvPolynomial.X (Sum.inr true))) = g^[k] o := by
    intro k
    induction k with
    | zero => simp [φ]
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep, ih]
  have hRa : R.eval a ∈ 𝔪 ^ j := by rw [Polynomial.eval_map]; exact hPa
  have hR' : 1 - o' * R.derivative.eval a ∈ 𝔪 := by
    rw [Polynomial.derivative_map, Polynomial.eval_map, ← neg_sub]
    exact 𝔪.neg_mem ho'
  have bound : ∀ k, g^[k] o - a ∈ 𝔪 ^ (min (k + 1) j) := by
    intro k
    induction k with
    | zero =>
      refine Ideal.pow_le_pow_right (min_le_left _ _) ?_
      simpa using hoa
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set b := g^[k] o
      obtain ⟨c, hc⟩ := Polynomial.binomExpansion R a (b - a)
      have hb : R.eval b = R.eval a + R.derivative.eval a * (b - a) + c * (b - a) ^ 2 := by
        rw [← hc]; congr 1; ring
      have he : g b - a = (1 - o' * R.derivative.eval a) * (b - a) - o' * R.eval a
          - o' * c * ((b - a) * (b - a)) := by
        show b - o' * R.eval b - a = _
        rw [hb]; ring
      rw [he]
      refine Ideal.sub_mem _ (Ideal.sub_mem _ ?_ ?_) ?_
      · refine Ideal.pow_le_pow_right (n := min (k + 1) j + 1) (by omega) ?_
        rw [pow_succ']
        exact Ideal.mul_mem_mul hR' ih
      · exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (min_le_right _ _) hRa)
      · refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (n := min (k + 1) j + min (k + 1) j)
          (by omega) ?_)
        rw [pow_add]
        exact Ideal.mul_mem_mul ih ih
  have hj := bound j
  rw [show min (j + 1) j = j by omega] at hj
  change φ (step^[j] (MvPolynomial.X (Sum.inr true))) - a ∈ 𝔪 ^ j
  rw [key]
  exact hj

end MumfordTateTateForms.LG

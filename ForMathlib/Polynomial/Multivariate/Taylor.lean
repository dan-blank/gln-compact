import ForMathlib.Compatibility02.LemmasPart03
later_mathlib

namespace MvPolynomial

variable {σ R S : Type*} [CommRing R] [CommRing S] {P : MvPolynomial σ R} {x : σ → R} {t : ℕ}

noncomputable def taylor (x : σ → R) : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  .ofAlgHom (aeval fun i ↦ X i + C (x i)) (aeval fun i ↦ X i - C (x i))
    (algHom_ext (by simp)) (algHom_ext (by simp))

@[simp] theorem taylor_X (i) : taylor x (X i) = X i + C (x i) := aeval_X ..

@[simp] theorem taylor_symm_X (i) : (taylor x).symm (X i) = X i - C (x i) := aeval_X ..

@[simp] theorem taylor_C (r) : taylor x (C r) = C r := (taylor x).commutes r

theorem taylor_monomial (m r) :
    taylor x (monomial m r) = C r * m.prod fun i (n : ℕ) ↦ (X i + C (x i)) ^ n :=
  aeval_monomial ..

theorem constantCoeff_taylor : constantCoeff (taylor x P) = eval x P := by
  induction P using induction_on <;> simp_all

theorem mem_ker_eval_pow_iff : P ∈ RingHom.ker (eval x) ^ t ↔ taylor x P ∈ idealOfVars σ R ^ t := by
  have eq : (idealOfVars σ R).comap (taylor x) = RingHom.ker (eval x) := by
    ext P
    rw [Ideal.mem_comap, ← pow_one (idealOfVars ..), mem_pow_idealOfVars_iff']
    simp [Finsupp.degree_eq_zero_iff, ← constantCoeff_taylor, constantCoeff_eq]
  rw [← Ideal.map_comap_of_surjective _ (taylor x).surjective (idealOfVars ..), eq, ← Ideal.map_pow,
    ← Ideal.mem_comap, Ideal.comap_map_of_bijective _ (taylor x).bijective]

theorem map_mem_ker_eval_pow_iff (f : R →+* S) : map f P ∈ RingHom.ker (eval (f ∘ x)) ^ t ↔
    ∀ α, α.degree < t → f ((taylor x P).coeff α) = 0 := by
  have commutes : taylor (f ∘ x) (map f P) = map f (taylor x P) := by
    induction P using induction_on <;> simp_all
  simp only [mem_ker_eval_pow_iff, mem_pow_idealOfVars_iff', commutes, coeff_map]

end MvPolynomial

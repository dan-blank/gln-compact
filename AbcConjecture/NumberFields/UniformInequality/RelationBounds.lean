module
public import AbcConjecture.NumberFields.Foundations.NumberFieldDefs

@[expose] public section

noncomputable section
namespace AbcNumberFields.UniformInequality
open MvPolynomial NumberField
open AbcFoundations.WittJets.PrimeClasses (ex ex_mem)

section Poly
variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}

def IsMon (f : MvPolynomial σ ℤ) (n : ℕ) : Prop := (∃ s, f = monomial s 1) ∧ f.totalDegree ≤ n
def Bd (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop := f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

theorem isMon_one : IsMon (1 : MvPolynomial σ ℤ) 0 := ⟨⟨0, by simp⟩, by simp⟩
theorem IsMon.mul (hf : IsMon f n) (hg : IsMon g n') : IsMon (f * g) (n + n') := by
  refine ⟨?_, (totalDegree_mul _ _).trans (add_le_add hf.2 hg.2)⟩
  obtain ⟨s, rfl⟩ := hf.1
  obtain ⟨s', rfl⟩ := hg.1
  exact ⟨s + s', by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
theorem IsMon.pow (hf : IsMon f n) (e : ℕ) : IsMon (f ^ e) (e * n) := by
  induction e with
  | zero => rw [pow_zero, zero_mul]; exact isMon_one
  | succ e ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf
theorem Bd.sub (hf : Bd f n c) (hg : Bd g n c') : Bd (f - g) n (c + c') := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hf.1 hg.1), fun a => ?_⟩
  rw [MvPolynomial.coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))
end Poly

section Field
variable {F : Type} [Field F] [NumberField F]

theorem logHouse_nonneg₆ (x : 𝓞 F) : 0 ≤ lh x := Real.log_nonneg (le_max_left _ _)
theorem abs_norm_le (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem lp_norm_le (x : 𝓞 F) : lp (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * lh x := by
  unfold lp lh
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ((abs_norm_le x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

end Field

end AbcNumberFields.UniformInequality

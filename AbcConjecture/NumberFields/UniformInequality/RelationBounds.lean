module
public import AbcConjecture.NumberFields.Foundations.NumberFieldDefs

@[expose] public section

noncomputable section
namespace AbcNumberFields.UniformInequality
open MvPolynomial NumberField
open AbcFoundations.WittJets.PrimeClasses (ex ex_mem)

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

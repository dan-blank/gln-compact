import AbcConjecture.NumberFields.BinaryForm.NumberField.Statement

noncomputable section
namespace AbcNumberFields.BinaryForm
open MvPolynomial NumberField Module AbcNumberFields.UniformInequality AbcNumberFields.F
open AbcFoundations.WittJets.PrimeClasses (ex)

def DiscData : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B' : ℝ),
  1 ≤ q → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → formEval G 0 1 ≠ 0 → 0 ≤ B' →
    (∀ i, lh (G.coeff i) ≤ B') →
    ∃ (Δ₀ : 𝓞 F) (u w : Polynomial (𝓞 F)), Δ₀ ≠ 0 ∧
      u * affinePart G + w * Polynomial.derivative (affinePart G) = Polynomial.C Δ₀ ∧
      lh Δ₀ ≤ 8 * q ^ 2 * (B' + 1)

def SizesBasic : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : ShearedPointData F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.Good q G a b B →
  (fieldConst (finrank ℚ F) q r : ℝ) * (lD F + B) ≤ AbcVojtaHyperbolicity.ht ((a : F) / b) →
    (∀ i, lh ((R.form G).coeff i) ≤ fieldConst (finrank ℚ F) q r * (lD F + B)) ∧
    r * lp R.nearConst ≤ fieldConst (finrank ℚ F) q r * (lD F + B) ∧
    lp R.splitConst ≤ fieldConst (finrank ℚ F) q r * (lD F + B) ∧
    lp R.bezoutValue ≤ fieldConst (finrank ℚ F) q r * (lD F + B) ∧
    lh (R.discriminant G) ≤ fieldConst (finrank ℚ F) q r * (lD F + B) ∧
    R.num ≠ 0 ∧ R.discriminant G ≠ 0 ∧
    lh R.num ≤ AbcVojtaHyperbolicity.ht ((a : F) / b) + fieldConst (finrank ℚ F) q r * (lD F + B) ∧
    lh R.den ≤ AbcVojtaHyperbolicity.ht ((a : F) / b) + fieldConst (finrank ℚ F) q r * (lD F + B) ∧
    finrank ℚ F * (AbcVojtaHyperbolicity.ht ((a : F) / b) - fieldConst (finrank ℚ F) q r * (lD F + B)) ≤
      lp (Algebra.norm ℤ R.num)

def DiscDataOf : Prop := AffineCoeff → AffineSeparable → ResultantData → DiscData
end AbcNumberFields.BinaryForm

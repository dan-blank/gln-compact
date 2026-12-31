import AbcConjecture.NumberFields.AllDegrees.BinaryForms
import AbcConjecture.NumberFields.BinaryForm.ConstantsStatement
import AbcConjecture.NumberFields.BinaryForm.NumberField.Defs

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Form
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField AbcNumberFields.UniformInequality AbcNumberFields.BinaryForm

def RelationSize : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : 𝓞 F) (o : ℝ), 2 ≤ r →
    G.IsHomogeneous q → 0 ≤ o → (∀ c, lh (G.coeff c) ≤ o) → r * lh s₀ ≤ o → lh n₀ ≤ o → lh M ≤ o →
    ∀ i, (formRelation r K G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K + 1 ∧
      ∀ c, lh ((formRelation r K G s₀ n₀ M i).coeff c) ≤ 2 * o

end AbcNumberFields.DegreeFree.Form

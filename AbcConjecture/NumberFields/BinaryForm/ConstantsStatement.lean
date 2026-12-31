module
public import AbcConjecture.NumberFields.BinaryForm.Defs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.BinaryForm
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField AbcNumberFields.UniformInequality

def RelationDegree : Prop :=
  ∀ (R : Type) [CommRing R] (q r K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R), 2 ≤ r → G.IsHomogeneous q →
    ∀ i, (relation R r K' G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K' + 1

def RelationCoeff : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (o : ℝ),
    2 ≤ r → 0 ≤ o → (∀ c, lh (G.coeff c) ≤ o) → r * lp s₀ ≤ o → lp n₀ ≤ o → lp M ≤ o →
    ∀ i c, lh ((relation (𝓞 F) r K' G s₀ n₀ M i).coeff c) ≤ 2 * o

end AbcNumberFields.BinaryForm

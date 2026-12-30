module
public import AbcConjecture.NumberFields.BinaryForm.Statement

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.BinaryForm
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField AbcNumberFields.UniformInequality

def maxOrder (q t : ℕ) : ℕ := 6 * q * (t + 1)
def lenParam (s q t : ℕ) : ℕ := 6 * (t + 1) * (q + 1) * (s + 1)
def calcSize (s m κ d q t : ℕ) : ℕ := sizeBound d q (maxOrder q t) s (lenParam s q t) m κ
def SizeFacts : Prop :=
  ∀ s m κ d q t : ℕ, 1 ≤ d → 3 ≤ q →
    (∀ j ≤ d, stageExp d q s (lenParam s q t) m κ j ≤ calcSize s m κ d q t) ∧
    Fintype.card (Letter (maxOrder q t)) ≤ calcSize s m κ d q t ∧ 5 ≤ calcSize s m κ d q t ∧ d + 1 ≤ calcSize s m κ d q t ∧
    m + 1 ≤ calcSize s m κ d q t ∧ q + (maxOrder q t) ^ 4 + leadPow q m + 1 ≤ calcSize s m κ d q t ∧
    2 ≤ maxOrder q t ∧ 5 * s + 2 ≤ lenParam s q t ∧
    10 * d * (2 * leadPow q m + 9 * d * q) ≤ calcSize s m κ d q t

def RelationDegree : Prop :=
  ∀ (R : Type) [CommRing R] (q r K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R), 2 ≤ r → G.IsHomogeneous q →
    ∀ i, (relation R r K' G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K' + 1

def RelationCoeff : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (o : ℝ),
    2 ≤ r → 0 ≤ o → (∀ c, lh (G.coeff c) ≤ o) → r * lp s₀ ≤ o → lp n₀ ≤ o → lp M ≤ o →
    ∀ i c, lh ((relation (𝓞 F) r K' G s₀ n₀ M i).coeff c) ≤ 2 * o

end AbcNumberFields.BinaryForm

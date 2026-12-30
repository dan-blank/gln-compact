import Mathlib

set_option autoImplicit false
noncomputable section
namespace ShimuraEffective
open MvPolynomial

def Big (R : ℕ) : Prop := 65536 ≤ R
def A (k R : ℕ) : ℕ := (ack 6)^[k] R
structure IsGrowthScale (F : ℕ → ℕ) : Prop where
  mono : Monotone F
  le : ∀ R, A 9 R ≤ F R
def IsSmallAlgebraicNumber {K : Type} [CommRing K] (R : ℕ) (z : K) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval z P = 0
def IsSmallPolynomial {σ K : Type} [CommRing K] (R : ℕ) (P : MvPolynomial σ K) : Prop := P.totalDegree ≤ R ∧ ∀ m, IsSmallAlgebraicNumber R (P.coeff m)

class FiniteCoordinates₂ (K α : Type) where
  ι : Type
  [fin : Fintype ι]
  e : α ≃ (ι → K)
attribute [instance] FiniteCoordinates₂.fin
instance (K : Type) : FiniteCoordinates₂ K K := ⟨Unit, (Equiv.funUnique Unit K).symm⟩
instance : FiniteCoordinates₂ ℝ ℂ := ⟨Fin 2, Complex.equivRealProd.trans (finTwoArrowEquiv ℝ).symm⟩
instance (K : Type) : FiniteCoordinates₂ K Unit := ⟨Empty, Equiv.ofUnique _ _⟩
instance (K α β : Type) [a : FiniteCoordinates₂ K α] [b : FiniteCoordinates₂ K β] : FiniteCoordinates₂ K (α × β) :=
  ⟨a.ι ⊕ b.ι, (a.e.prodCongr b.e).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm⟩
instance (K σ α : Type) [Fintype σ] [a : FiniteCoordinates₂ K α] : FiniteCoordinates₂ K (σ → α) :=
  ⟨σ × a.ι, (Equiv.arrowCongr (.refl σ) a.e).trans (Equiv.curry _ _ _).symm⟩
instance (K σ τ α : Type) [Fintype σ] [Fintype τ] [FiniteCoordinates₂ K α] : FiniteCoordinates₂ K (Matrix σ τ α) := inferInstanceAs (FiniteCoordinates₂ K (σ → τ → α))
def cd (K α : Type) [FiniteCoordinates₂ K α] : ℕ := Fintype.card (FiniteCoordinates₂.ι K α)

structure FieldRelationFamily (K : Type) where
  W : Type
  r : W → K → K → Prop
section
variable {K : Type} [Field K] (T : FieldRelationFamily K) {α β : Type} [FiniteCoordinates₂ K α] [FiniteCoordinates₂ K β] (R : ℕ)
def ev (a : α) (P : MvPolynomial (FiniteCoordinates₂.ι K α) K) : K := eval (FiniteCoordinates₂.e a) P
def Eqv (w : T.W) (a : α) (w' : T.W) (a' : α) : Prop :=
  ∀ P Q, IsSmallPolynomial R P → IsSmallPolynomial R Q → (T.r w (ev a P) (ev a Q) ↔ T.r w' (ev a' P) (ev a' Q))
def Dfn (S : T.W → α → Prop) : Prop := ∀ w a w' a', Eqv T R w a w' a' → S w a → S w' a'
variable (K)
def Pol (f : α → β) : Prop := ∀ j, ∃ P, IsSmallPolynomial R P ∧ ∀ a, FiniteCoordinates₂.e (K := K) (f a) j = ev a P
def Als (b : β) : Prop := ∀ j, IsSmallAlgebraicNumber R (FiniteCoordinates₂.e (K := K) b j)
end
end ShimuraEffective

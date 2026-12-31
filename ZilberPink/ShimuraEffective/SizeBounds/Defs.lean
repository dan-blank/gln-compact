import Mathlib

noncomputable section
namespace ShimuraEffective
open MvPolynomial

def Big (R : ℕ) : Prop := 65536 ≤ R
def A (k R : ℕ) : ℕ := (ack 6)^[k] R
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

end ShimuraEffective

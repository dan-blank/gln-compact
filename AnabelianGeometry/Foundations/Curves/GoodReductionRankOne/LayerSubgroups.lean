import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReduction.Statement

noncomputable section

namespace PadicSections
namespace G

open B

section Vocab

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L}

def grdOneD (W : ValuationSubring (twT k₁ L A l (Set.range S))) : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)) where
  carrier := {σ | ∀ y, σ y ∈ W ↔ y ∈ W}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {σ τ} hσ hτ y => (hσ (τ y)).trans (hτ y)
  inv_mem' := fun {σ} hσ y => by
    have := hσ (σ⁻¹ y)
    rw [show σ (σ⁻¹ y) = y from AlgEquiv.apply_symm_apply σ y] at this
    exact this.symm

def grdOneH (N : IntermediateField L (twT k₁ L A l (Set.range S))) : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)) :=
  IntermediateField.fixingSubgroup N

def grdOneH0 (N : IntermediateField L (twT k₁ L A l (Set.range S))) : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)) :=
  (Subgroup.closure ({x | ∃ h ∈ grdOneH N, x = h ^ l} ∪
      {x | ∃ a ∈ grdOneH N, ∃ b ∈ grdOneH N, x = a * b * a⁻¹ * b⁻¹} ∪
      {x | x ∈ grdOneH N ∧ ∃ W : towerPlace k₁ L A l (Set.range S), x ∈ twStab W})).topologicalClosure

end Vocab

end G
end PadicSections

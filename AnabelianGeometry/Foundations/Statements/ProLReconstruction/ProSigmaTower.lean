import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

variable (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

def IsSigmaNumber (Si : Set ℕ) (m : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ m → q ∈ Si

def sgT (Si : Set ℕ) (S : Set (HPlace k L)) : IntermediateField L A :=
  ⨆ E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      IsSigmaNumber Si (Module.finrank L E) ∧ twUnramOff k L A S E}, E.1

abbrev sigmaGaloisGroup (Si : Set ℕ) (S : Set (HPlace k L)) : Type := sgT k L A Si S ≃ₐ[L] sgT k L A Si S

def sigmaTowerPlace (Si : Set ℕ) (S : Set (HPlace k L)) : Type :=
  {W : ValuationSubring (sgT k L A Si S) // W ≠ ⊤ ∧
    ∀ c : k, algebraMap L (sgT k L A Si S) (algebraMap k L c) ∈ W}

variable {k L A}

def sigmaPlaceStabilizer {Si : Set ℕ} {S : Set (HPlace k L)} (W : sigmaTowerPlace k L A Si S) : Subgroup (sigmaGaloisGroup k L A Si S) where
  carrier := {σ | ∀ a, σ a ∈ W.1 ↔ a ∈ W.1}
  one_mem' := fun a => Iff.rfl
  mul_mem' := fun {σ τ} hσ hτ a => (hσ (τ a)).trans (hτ a)
  inv_mem' := fun {σ} hσ a => by
    have := hσ (σ⁻¹ a)
    rw [show σ (σ⁻¹ a) = a from AlgEquiv.apply_symm_apply σ a] at this
    exact this.symm

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

end ProSigmaTower
end G
end PadicSections

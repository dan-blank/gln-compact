import ZilberPink.Siegel.Defs
import ZilberPink.UniversalFamily.Statement

set_option autoImplicit false
noncomputable section
namespace HypothesesPart1.AR
open Matrix Complex SiegelZilberPink NumberField IsDedekindDomain
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ}

abbrev Y (g n : ℕ) := Pt g × (SymplecticIndex g → ℝ) × (Fin n → ℂ)
abbrev Cd (g M n : ℕ) := (LevelCharacteristic g M × LevelCharacteristic g M) ⊕ (LevelCharacteristic g M × LevelCharacteristic g M) ⊕ Fin n
def thz (τ : Pt g) (y : SymplecticIndex g → ℚ) (z : Fin g → ℂ) : ℂ :=
  ∑' l : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => l j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ (b + z) - a ⬝ᵥ b / 2)
def xc (M : ℕ) (τ : Pt g) (p : SymplecticIndex g → ℝ) (c : LevelCharacteristic g M) : ℂ := thz τ (fun i => ((c i : ℕ) : ℚ) / M) (per τ p)
def co (M : ℕ) (x : Y g n) : Cd g M n → ℂ
  | .inl c => thetaNull₂ M x.1 c.1 / thetaNull₂ M x.1 c.2
  | .inr (.inl c) => xc M x.1 x.2.1 c.1 / xc M x.1 x.2.1 c.2
  | .inr (.inr j) => ex (x.2.2 j)
def Lift (M : ℕ) (ξ : Cd g M n → ℂ) (x : Y g n) : Prop := x.1 ∈ siegel g ∧ co M x = ξ
end HypothesesPart1.AR

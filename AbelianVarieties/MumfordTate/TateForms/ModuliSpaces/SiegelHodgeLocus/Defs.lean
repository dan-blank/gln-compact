import AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaFrames.Defs

open Complex Matrix

namespace MumfordTateTateForms.AH

variable {g d e : ℕ} {J : Type} [Fintype J] [DecidableEq J]

def Red (C : ℝ) (u : Mat ℂ g) : Prop :=
  Sieg u ∧ (∀ i j, |(u i j).re| ≤ 1) ∧ (∀ i, 1 ≤ C * (u i i).im) ∧
    (∀ i j, |(u i j).im| ≤ C * (u j j).im) ∧
    ∀ x : Fin g → ℝ, ∑ i, (u i i).im * x i ^ 2 ≤ C * (x ⬝ᵥ u.map im *ᵥ x)
def Bd (H : ℝ) (u : Mat ℂ g) : Prop := Reg H u ∧ nm u ≤ H
def Act (β : Mat ℤ (g + g)) (Ω u A : Mat ℂ g) : Prop :=
  Sieg Ω ∧ Sieg u ∧ IsUnit A ∧ NormalizedPeriodMatrix Ω * β.map (↑) = A * NormalizedPeriodMatrix u
def HolS (Ψ : Mat ℂ g → ℂ) : Prop :=
  ∀ (d : ℕ) (X : Set (Fin d → ℂ)) (Φ : (Fin d → ℂ) → Mat ℂ g), IsOpen X → (∀ z ∈ X, Sieg (Φ z)) →
    (∀ i j, DifferentiableOn ℂ (fun z => Φ z i j) X) → DifferentiableOn ℂ (fun z => Ψ (Φ z)) X

abbrev FactorCharacteristic (g : ℕ) := ℂ × (Fin (g + g) → ℝ)
noncomputable def sec (Ω : Mat ℂ g) (p : FactorCharacteristic g) : (Fin (g + g) → ℝ) → ℂ := p.1 • tr p.2 (thetaConstantWithChar Ω)
noncomputable def jt (Ω : Mat ℂ g) (p : FactorCharacteristic g) (L : List (Fin g)) : ℂ :=
  p.1 * L.foldr pd (hth Ω p.2) 0
noncomputable def sup (Ω : Mat ℂ g) : ℝ := ⨆ x, ‖thetaConstantWithChar Ω x‖

def ProjectiveImmersionSiegel (g : ℕ) : Prop := ∀ (U : Set ℂ) (W : ℂ → Mat ℂ g) (c : ℂ), IsOpen U → 0 ∈ U →
  (∀ i j, DifferentiableOn ℂ (fun t => W t i j) U) → (∀ t ∈ U, Sieg (W t)) →
  (∀ N m, N ≠ 0 → deriv (fun t => thetaConstantWithChar (W t) (rr N m)) 0 = c * thetaConstantWithChar (W 0) (rr N m)) →
  ∀ i j, deriv (fun t => W t i j) 0 = 0
def HasRed (g : ℕ) (C : ℝ) : Prop :=
  ∀ Ω : Mat ℂ g, Sieg Ω → ∃ β u A, IsSymplecticMatrix β ∧ Red C u ∧ Act β Ω u A
end MumfordTateTateForms.AH

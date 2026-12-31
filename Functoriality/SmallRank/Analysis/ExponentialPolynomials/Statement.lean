import Mathlib

namespace CellEstimates.ExpPolynomialsAndLatticeHeights
open Complex MeasureTheory Set

noncomputable def polyShift {B : Type*} [AddCommGroup B] [Module ℂ B] (Q : Polynomial ℂ) (α : ℝ)
    (υ : ℝ → B) : ℝ → B := fun x => ∑ k ∈ Q.support, Q.coeff k • υ (x + k * α)

noncomputable def expPoly : Submodule ℂ (ℝ → ℂ) :=
  Submodule.span ℂ {f | ∃ (k : ℕ) (z : ℂ), f = fun x : ℝ => (x : ℂ) ^ k * cexp (z * x)}

def ExponentialPolynomialOfTwoRecurrences : Prop :=
  ∀ (α β : ℝ) (Q Q' : Polynomial ℂ), Irrational (α / β) → Q.eval 0 ≠ 0 → Q'.eval 0 ≠ 0 →
    ∃ E : Submodule ℂ (ℝ → ℂ), FiniteDimensional ℂ E ∧ E ≤ expPoly ∧
      (∀ f ∈ E, ∀ t : ℝ, (fun x => f (x + t)) ∈ E) ∧
      ∃ (m : ℕ) (e : Fin m → ℝ → ℂ) (pt : Fin m → ℝ), (∀ i, e i ∈ E) ∧
        ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (υ : ℝ → B),
          Continuous υ → polyShift Q α υ = 0 → polyShift Q' β υ = 0 →
            ∀ x, υ x = ∑ i, e i x • υ (pt i)

noncomputable def inverseMellinIntegral (σ : ℝ) (G : ℂ → ℂ) (u : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ, (u : ℂ) ^ ((σ : ℂ) + y * I) * G (σ + y * I)

noncomputable def mellinIntegrand (c : ℝ → ℂ) (s : ℂ) (u : ℝ) : ℂ := c u * (u : ℂ) ^ (-s) / u

noncomputable def mellinTransform (c : ℝ → ℂ) (s : ℂ) : ℂ := ∫ u in Ioi (0 : ℝ), mellinIntegrand c s u

def Rapid (G : ℂ → ℂ) (a b : ℝ) : Prop :=
  ∀ N : ℕ, ∃ K : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖G s‖ * (1 + |s.im|) ^ N ≤ K

def ThreeGrowthBounds {ι : Type} (τ : ι → ℝ) (A B : ι → ℝ → ℂ) (ϱ : ι → ℂ) (c : ℝ → ℂ) (C ς : ℝ) : Prop :=
  (∃ Λ : ℝ, ∀ u ≥ 1, ∃ T, u ≤ τ T ∧ τ T ≤ Λ * u) ∧ (∀ T, 1 ≤ ‖ϱ T‖) ∧
  (∀ T, ∀ u > 0, A T u = B T u) ∧
  ∃ K : ℝ, ∀ T, ∀ u > 0, ‖A T u - ϱ T * c u‖ ≤ K * (u ^ ς * τ T ^ (C - 2 * ς)) ∧
    ‖B T u‖ ≤ K * (u ^ (-ς) * τ T ^ C) ∧ ‖c u‖ ≤ K * u ^ ς

end CellEstimates.ExpPolynomialsAndLatticeHeights

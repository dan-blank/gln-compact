import PCurvature.Hull.Words.Defs

noncomputable section
namespace PCurvatureTheory.Hull
open Filter Topology NumberField Module
open Fintype (card)

variable {F : Type} [Field F] [NumberField F] (m σ : Type) [Fintype m] [Fintype σ] [DecidableEq σ]

def Scales (ι : F →+* ℂ) : Prop :=
  ∀ (B : Bool → Box m σ) (A : ∀ b, (B b).I → (B b).J → F) (w : ℕ) (L a a' : Bool → ℝ), (∀ b, a b < a' b) → ∀ t > (0 : ℝ), ∀ t' > (0 : ℝ), ∀ ε > 0,
    let rank (a : Bool → ℝ) (n : ℕ) : ℝ := finrank F ↥(⨆ b, (B b).hull ι (A b) w (L b) (a b) n) / n ^ card σ
    ∀ᶠ N : ℕ in atTop, rank a ⌊t * N⌋₊ ≤ rank a' ⌊t' * N⌋₊ + ε

end PCurvatureTheory.Hull

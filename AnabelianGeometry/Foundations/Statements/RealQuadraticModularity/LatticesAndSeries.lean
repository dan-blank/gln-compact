import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.PoissonSummation
import AnabelianGeometry.Foundations.AutomorphicForms.HilbertModularity.PeriodicTwist
import AnabelianGeometry.Foundations.Statements.RealQuadraticModularity.GroupAction

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace LatticeNeighbourCongruence

open Classical NumberField Finset
open scoped nonZeroDivisors

section

variable {F : Type} [Field F] [NumberField F]

def RowLattice₃ (𝔞 𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F) : Set (Fin 2 → F) :=
  {v | v 0 ∈ 𝔞.1 ∧ v 1 - v 0 * ξ ∈ 𝔟.1}

def mv (L : Set (Fin 2 → F)) (γ : Matrix.SpecialLinearGroup (Fin 2) F) : Set (Fin 2 → F) :=
  (fun v => Matrix.vecMul v γ.1) '' L

def RowLatticeNeighbours (𝔭' 𝔞 𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F) : Set (Set (Fin 2 → F)) :=
  {L | L = RowLattice₃ (𝔭' * 𝔞) 𝔟 ξ ∨ ∃ j ∈ (𝔟 / 𝔞).1, L = RowLattice₃ 𝔞 (𝔭' * 𝔟) (ξ + j)}

def fs (x : Ideal (𝓞 F) → ℂ) (𝔱 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F) (z : HilbertQuasimodularForms.T F → ℂ) : ℂ :=
  ((FractionalIdeal.absNorm 𝔱.1 : ℚ) : ℂ) * ∑' ν : F, if HilbertQuasimodularForms.IsTotallyPositiveElement ν ∧ ν ∈ 𝔱.1 then
    x (((FractionalIdeal.spanSingleton (𝓞 F)⁰ ν * (𝔱⁻¹).1 : FractionalIdeal (𝓞 F)⁰ F) :
        Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F)) *
      HilbertQuasimodularForms.eF ν (fun τ => z τ + ((τ ξ : ℝ) : ℂ)) else 0

def HasNormSquareGrowth (x : Ideal (𝓞 F) → ℂ) : Prop := ∀ 𝔫 : Ideal (𝓞 F), 𝔫 ≠ ⊥ → ‖x 𝔫‖ ≤ (Ideal.absNorm 𝔫 : ℝ) ^ 2

end

def L1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝔞 𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F),
  (∀ (𝔞' 𝔟' : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ' : F),
    RowLattice₃ 𝔞 𝔟 ξ = RowLattice₃ 𝔞' 𝔟' ξ' ↔ 𝔞 = 𝔞' ∧ 𝔟 = 𝔟' ∧ ξ - ξ' ∈ (𝔟 / 𝔞).1) ∧
  ∀ γ : Matrix.SpecialLinearGroup (Fin 2) F, ∃ (𝔞' 𝔟' : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ' : F),
    ∀ 𝔠 : (FractionalIdeal (𝓞 F)⁰ F)ˣ, mv (RowLattice₃ (𝔠 * 𝔞) (𝔠 * 𝔟) ξ) γ = RowLattice₃ (𝔠 * 𝔞') (𝔠 * 𝔟') ξ'

def L2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝔭 : Ideal (𝓞 F)), 𝔭.IsMaximal →
  ∀ 𝔭' : (FractionalIdeal (𝓞 F)⁰ F)ˣ, 𝔭'.1 = (𝔭 : FractionalIdeal (𝓞 F)⁰ F) →
  ∀ (𝔞 𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F),
    (∀ (𝔞' 𝔟' : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ' : F), RowLattice₃ 𝔞' 𝔟' ξ' ∈ RowLatticeNeighbours 𝔭' 𝔞 𝔟 ξ ↔
      RowLattice₃ (𝔭' * 𝔞) (𝔭' * 𝔟) ξ ⊂ RowLattice₃ 𝔞' 𝔟' ξ' ∧ RowLattice₃ 𝔞' 𝔟' ξ' ⊂ RowLattice₃ 𝔞 𝔟 ξ) ∧
    (RowLatticeNeighbours 𝔭' 𝔞 𝔟 ξ).ncard = Ideal.absNorm 𝔭 + 1 ∧
    ∀ L ∈ RowLatticeNeighbours 𝔭' 𝔞 𝔟 ξ, ∃ (γ : Matrix.SpecialLinearGroup (Fin 2) F)
      (𝔞' 𝔟' : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ' : F),
      mv (RowLattice₃ 𝔞 𝔟 ξ) γ = RowLattice₃ 𝔞' 𝔟' ξ' ∧ mv L γ = RowLattice₃ (𝔭' * 𝔞') 𝔟' ξ'

def S1 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ x : Ideal (𝓞 F) → ℂ, HasNormSquareGrowth x → ∀ (𝔱 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F),
    DifferentiableOn ℂ (fs x 𝔱 ξ) (HilbertQuasimodularForms.UpperHalfPlaneProduct F) ∧ (∀ j ∈ (𝔱⁻¹).1, fs x 𝔱 (ξ + j) = fs x 𝔱 ξ) ∧
    ∀ (μ : F) (𝔱' : (FractionalIdeal (𝓞 F)⁰ F)ˣ), HilbertQuasimodularForms.IsTotallyPositiveElement μ →
      𝔱'.1 = FractionalIdeal.spanSingleton (𝓞 F)⁰ μ * 𝔱.1 → ∀ z : HilbertQuasimodularForms.T F → ℂ,
        fs x 𝔱' ξ z = (∏ τ : HilbertQuasimodularForms.T F, ((τ μ : ℝ) : ℂ)) *
          fs x 𝔱 (μ * ξ) (fun τ => ((τ μ : ℝ) : ℂ) * z τ)

def S2 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ x : Ideal (𝓞 F) → ℂ, HasNormSquareGrowth x → ∀ (𝔭 : Ideal (𝓞 F)), 𝔭.IsMaximal →
  ∀ 𝔭' : (FractionalIdeal (𝓞 F)⁰ F)ˣ, 𝔭'.1 = (𝔭 : FractionalIdeal (𝓞 F)⁰ F) →
  ∀ (𝔱 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F) (R : Finset F), ((discr F : ℤ) : 𝓞 F) ∉ 𝔭 →
    (∀ 𝔫 : Ideal (𝓞 F), (¬ 𝔭 ∣ 𝔫 → x (𝔭 * 𝔫) = x 𝔭 * x 𝔫) ∧
      x 𝔭 * x (𝔭 * 𝔫) = x (𝔭 ^ 2 * 𝔫) + (Ideal.absNorm 𝔭 : ℂ) * x 𝔫) →
    (∀ j ∈ R, j ∈ (𝔱⁻¹).1) → (∀ i ∈ (𝔱⁻¹).1, ∃! j, j ∈ R ∧ i - j ∈ (𝔭' / 𝔱).1) →
    ∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct F, fs x (𝔭' * 𝔱) ξ z + ∑ j ∈ R, fs x (𝔱 / 𝔭') (ξ + j) z = x 𝔭 * fs x 𝔱 ξ z

end LatticeNeighbourCongruence
end G
end PadicSections

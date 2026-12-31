import Mathlib
import AnabelianGeometry.Foundations.Statements.HeckeCongruence.HeckeRecursion

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace Cv

open Classical NumberField Finset
open scoped nonZeroDivisors
open RealQuadraticModularity (Fx Qb pu IsFrobeniusAtValuationSubring)
open LatticeNeighbourCongruence (RowLattice₃ mv)
open HeckeRecursionCongruence (HasNormPowerBound)
open PadicProModularity (IsPositiveOneModInIdeal)

section
variable {F : Type} [Field F] [NumberField F]
def hp (V : HilbertQuasimodularForms.T F → ℤ) (n : ℝ) (ν : F) : ℂ := ∏ τ : HilbertQuasimodularForms.T F, (((τ ν : ℝ) ^ ((((V τ : ℤ) : ℝ) - n) / 2) : ℝ) : ℂ)
def fv (V : HilbertQuasimodularForms.T F → ℤ) (x : Ideal (𝓞 F) → ℂ) (𝔱 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F) (z : HilbertQuasimodularForms.T F → ℂ) : ℂ :=
  ((FractionalIdeal.absNorm 𝔱.1 : ℚ) : ℂ) * ∑' ν : F, if HilbertQuasimodularForms.IsTotallyPositiveElement ν ∧ ν ∈ 𝔱.1 then
    x (((FractionalIdeal.spanSingleton (𝓞 F)⁰ ν * (𝔱⁻¹).1 : FractionalIdeal (𝓞 F)⁰ F) :
        Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F)) * hp V 2 ν *
      HilbertQuasimodularForms.eF ν (fun τ => z τ + ((τ ξ : ℝ) : ℂ)) else 0
def ct (N : ℕ) (a : 𝓞 F → ℂ) : 𝓞 F → ℂ := fun ν => if (N : 𝓞 F) ∣ ν - 1 then a ν else 0
end

def S1 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → ∀ (V : HilbertQuasimodularForms.T F → ℤ) (e : ℕ) (x : Ideal (𝓞 F) → ℂ), HasNormPowerBound e x → ∀ (𝔱 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F),
  DifferentiableOn ℂ (fv V x 𝔱 ξ) (HilbertQuasimodularForms.UpperHalfPlaneProduct F) ∧ (∀ j ∈ (𝔱⁻¹).1, fv V x 𝔱 (ξ + j) = fv V x 𝔱 ξ) ∧
  ∀ (μ : F) (𝔱' : (FractionalIdeal (𝓞 F)⁰ F)ˣ), HilbertQuasimodularForms.IsTotallyPositiveElement μ → 𝔱'.1 = FractionalIdeal.spanSingleton (𝓞 F)⁰ μ * 𝔱.1 → ∀ z : HilbertQuasimodularForms.T F → ℂ,
    fv V x 𝔱' ξ z = hp V 0 μ * fv V x 𝔱 (μ * ξ) (fun τ => ((τ μ : ℝ) : ℂ) * z τ)

end Cv
end G
end PadicSections

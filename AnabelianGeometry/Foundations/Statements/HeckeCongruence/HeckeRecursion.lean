import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.ProModularity.Shifts
import AnabelianGeometry.Foundations.Statements.RealQuadraticModularity.LatticesAndSeries

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace HeckeRecursionCongruence

open Classical NumberField Finset
open scoped nonZeroDivisors
open LatticeNeighbourCongruence (RowLattice₃ mv L1 L2 A4 A6)
open RealQuadraticModularity (Fx Qb pu IsFrobeniusAtValuationSubring sr)
open PadicProModularity (Mw IsModularCoefficientSeries MatchesFrobeniusData HasShiftsWithPrimesIn IsEisensteinTraceRep HasIntegralTraceBounds IsProModularOver FiniteSystemStatement cy)

section
variable {F : Type} [Field F] [NumberField F]

def kk (w : ℕ) (ι : HilbertQuasimodularForms.T F → ℕ) : HilbertQuasimodularForms.T F → ℤ := fun τ => (w : ℤ) + 1 - 2 * (ι τ : ℤ)

def fw (w : ℕ) (ι : HilbertQuasimodularForms.T F → ℕ) (x : Ideal (𝓞 F) → ℂ) (𝔱 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F) (z : HilbertQuasimodularForms.T F → ℂ) : ℂ :=
  ((((FractionalIdeal.absNorm 𝔱.1 : ℚ) : ℝ) ^ (((w : ℝ) + 1) / 2) : ℝ) : ℂ) * ∑' ν : F, if HilbertQuasimodularForms.IsTotallyPositiveElement ν ∧ ν ∈ 𝔱.1 then
    x (((FractionalIdeal.spanSingleton (𝓞 F)⁰ ν * (𝔱⁻¹).1 : FractionalIdeal (𝓞 F)⁰ F) :
        Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F)) / (∏ τ : HilbertQuasimodularForms.T F, ((τ ν : ℝ) : ℂ) ^ ι τ) *
      HilbertQuasimodularForms.eF ν (fun τ => z τ + ((τ ξ : ℝ) : ℂ)) else 0

def HasNormPowerBound (e : ℕ) (x : Ideal (𝓞 F) → ℂ) : Prop := ∀ 𝔫 : Ideal (𝓞 F), 𝔫 ≠ ⊥ → ‖x 𝔫‖ ≤ (Ideal.absNorm 𝔫 : ℝ) ^ e

end

def S1 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ (w e : ℕ) (ι : HilbertQuasimodularForms.T F → ℕ) (x : Ideal (𝓞 F) → ℂ), HasNormPowerBound e x → ∀ (𝔱 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F),
    DifferentiableOn ℂ (fw w ι x 𝔱 ξ) (HilbertQuasimodularForms.UpperHalfPlaneProduct F) ∧ (∀ j ∈ (𝔱⁻¹).1, fw w ι x 𝔱 (ξ + j) = fw w ι x 𝔱 ξ) ∧
    ∀ (μ : F) (𝔱' : (FractionalIdeal (𝓞 F)⁰ F)ˣ), HilbertQuasimodularForms.IsTotallyPositiveElement μ →
      𝔱'.1 = FractionalIdeal.spanSingleton (𝓞 F)⁰ μ * 𝔱.1 → ∀ z : HilbertQuasimodularForms.T F → ℂ,
        fw w ι x 𝔱' ξ z = (∏ τ : HilbertQuasimodularForms.T F, (((τ μ : ℝ) ^ (((kk w ι τ : ℤ) : ℝ) / 2) : ℝ) : ℂ)) *
          fw w ι x 𝔱 (μ * ξ) (fun τ => ((τ μ : ℝ) : ℂ) * z τ)

def P0 (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (w : ℕ) (D a : Ideal (𝓞 (Fx W)) → Qb) (𝔭 : Ideal (𝓞 (Fx W))) : Prop :=
  a 𝔭 ≠ 0 ∧ D 𝔭 = (Ideal.absNorm 𝔭 : Qb) ^ w ∧ Ideal.absNorm 𝔭 % 4 = 1

end HeckeRecursionCongruence
end G
end PadicSections

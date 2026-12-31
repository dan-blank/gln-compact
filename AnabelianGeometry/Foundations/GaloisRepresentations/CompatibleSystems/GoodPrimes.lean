import Mathlib
import AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.RealCyclicChains
import AnabelianGeometry.Foundations.Statements.RealQuadraticModularity.LevelGamma1

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace CompatibleSystemConstruction

open Classical NumberField Finset
open scoped commutatorElement
open RealQuadraticModularity (Fx Qb pu IsFrobeniusAtValuationSubring sr)

section
variable {F : Type} [Field F] [NumberField F]
def IsGoodPrimeAway (l : ℕ) (St : Finset (Ideal (𝓞 F))) (𝔭 : Ideal (𝓞 F)) : Prop := 𝔭.IsMaximal ∧ (l : 𝓞 F) ∉ 𝔭 ∧ 𝔭 ∉ St
def SatisfiesHeckeRecursion (l : ℕ) (St : Finset (Ideal (𝓞 F))) (y : Ideal (𝓞 F) → Qb) : Prop :=
  y ⊤ = 1 ∧ (∀ 𝔫, ¬ IsCoprime 𝔫 (Ideal.span {(l : 𝓞 F)}) → y 𝔫 = 0) ∧ (∀ 𝔮 ∈ St, ∀ 𝔫, y (𝔮 * 𝔫) = y 𝔫) ∧
    ∀ 𝔭 𝔫 : Ideal (𝓞 F), IsGoodPrimeAway l St 𝔭 → ‖((y 𝔭 : Qb) : ℂ)‖ ≤ (Ideal.absNorm 𝔭 : ℝ) + 1 ∧ (¬ 𝔭 ∣ 𝔫 → y (𝔭 * 𝔫) = y 𝔭 * y 𝔫) ∧
      y 𝔭 * y (𝔭 * 𝔫) = y (𝔭 ^ 2 * 𝔫) + (Ideal.absNorm 𝔭 : Qb) * y 𝔫
def wt (k : HilbertQuasimodularForms.T F → ℕ) : HilbertQuasimodularForms.T F → ℤ := fun τ => 2 + 2 * (k τ : ℤ)
def dm (k : HilbertQuasimodularForms.T F → ℕ) : ℕ := ∏ τ : HilbertQuasimodularForms.T F, (2 * k τ + 1)
end

def HasBoundedForms (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (M : ℕ) (𝒜 : Finset (Ideal (𝓞 (Fx W)))) (k : HilbertQuasimodularForms.T (Fx W) → ℕ) (y : Ideal (𝓞 (Fx W)) → Qb) : Prop :=
  ∀ 𝔱 ∈ 𝒜, HilbertQuasimodularForms.IsHilbertModular (HilbertQuasimodularForms.Γ (Fx W) M) (wt k) (HilbertQuasimodularForms.ev (sr W y k 𝔱 1)) ∧
    ∃ B : ℝ, ∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct (Fx W), HilbertQuasimodularForms.ph (wt k) (HilbertQuasimodularForms.ev (sr W y k 𝔱 1)) z ≤ B

variable (l : ℕ) [Fact l.Prime]

end CompatibleSystemConstruction
end G
end PadicSections

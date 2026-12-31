import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleSystems.Weight
import AnabelianGeometry.Foundations.Statements.HeckeCongruence.Part02

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace CompatibleSystemConstruction

open Classical NumberField Finset MeasureTheory
open RealQuadraticModularity (Fx Qb sr)

section
variable {F : Type} [Field F] [NumberField F]
def Bd (V : HilbertQuasimodularForms.T F → ℤ) (f : (HilbertQuasimodularForms.T F → ℂ) → ℂ) : Prop := (∃ Δ, HilbertQuasimodularForms.IsFiniteIndexInModularGroup Δ ∧ HilbertQuasimodularForms.IsHilbertModular Δ V f) ∧ ∃ B : ℝ, ∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct F, HilbertQuasimodularForms.ph V f z ≤ B
def sc (V : HilbertQuasimodularForms.T F → ℤ) (μ : F) (f : (HilbertQuasimodularForms.T F → ℂ) → ℂ) : (HilbertQuasimodularForms.T F → ℂ) → ℂ := fun z => Cv.hp V 0 μ * f fun τ => ((τ μ : ℝ) : ℂ) * z τ
def sq (y : Ideal (𝓞 F) → Qb) (X : ℝ) : ℝ :=
  ∑ᶠ 𝔫 ∈ {𝔫 : Ideal (𝓞 F) | (Ideal.absNorm 𝔫 : ℝ) ≤ X}, ‖((y 𝔫 : Qb) : ℂ)‖ ^ 2 / Ideal.absNorm 𝔫
def sg (T : Finset (Ideal (𝓞 F))) : ℝ := ∏ 𝔭 ∈ T, ((Ideal.absNorm 𝔭 : ℝ) + 1)
def MomentBoundTwoPrimeSets (l : ℕ) (St : Finset (Ideal (𝓞 F))) (h K : ℕ) (y : Fin (h * K) → Ideal (𝓞 F) → Qb) : Prop :=
  ∀ T T' : Finset (Ideal (𝓞 F)), (∀ 𝔭 ∈ T ∪ T', IsGoodPrimeAway l St 𝔭) →
    |∑ i, (∏ 𝔭 ∈ T, ‖((y i 𝔭 : Qb) : ℂ)‖ ^ 2) * (∏ 𝔭 ∈ T', ‖((y i 𝔭 : Qb) : ℂ)‖ ^ 2) -
      h * K * sg T * sg T' * ∏ 𝔭 ∈ T ∩ T', (2 * (Ideal.absNorm 𝔭 : ℝ) + 1) / (Ideal.absNorm 𝔭 + 1)| ≤ h * (sg T * sg T') ^ 3
end
def C1 (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (𝒜 : Finset (Ideal (𝓞 (Fx W)))) : Prop := RealQuadraticModularity.IsNarrowClassRepresentatives W 𝒜 ∧ ∀ 𝔱 ∈ 𝒜, ∀ 𝔱' ∈ 𝒜, ∀ α β : 𝓞 (Fx W),
  HilbertQuasimodularForms.Pos α → HilbertQuasimodularForms.Pos β → Ideal.span {α} * 𝔱 = Ideal.span {β} * 𝔱' → 𝔱 = 𝔱'
def L2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F) (l : ℕ) (St : Finset (Ideal (𝓞 F))) (h : ℕ) (B : Ideal (𝓞 F) → Fin h → Fin h → Finset (IntegralParamQuaternionAlgebra a b)ˣ) (k : HilbertQuasimodularForms.T F → ℕ) y, l.Prime → IsTotallyDefinite a b →
  B1 l St B → B2 l St B → IsEigenvalueFamily₂ l St B k y → MomentBoundTwoPrimeSets l St h (dm k) y
def L7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (l h : ℕ) (St : Finset (Ideal (𝓞 F))) (c : ℝ), l.Prime → 0 < c →
  ∃ (η : ℝ) (K₀ : ℕ), 0 < η ∧ ∀ K, K₀ ≤ K → ∀ y : Fin (h * K) → Ideal (𝓞 F) → Qb, (∀ i, SatisfiesHeckeRecursion l St (y i)) → MomentBoundTwoPrimeSets l St h K y →
    2 * #{i | sq (y i) (c * K) < η * K} ≤ K

end CompatibleSystemConstruction
end G
end PadicSections

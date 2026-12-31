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

def G2 : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (j : Qb →+* PadicAlgCl l) (St 𝒜 : Finset (Ideal (𝓞 (Fx W)))) (M : ℕ)
  (k : HilbertQuasimodularForms.T (Fx W) → ℕ) (y : Ideal (𝓞 (Fx W)) → Qb), TwoAdicTraceWeights.IsOpenContainingConjugations W → 2 ≤ Module.finrank ℚ (Fx W) → PrimeExponentGaloisCohomology.AreMaximalAwayFromPrime l W St → M ≠ 0 → RealQuadraticModularity.IsNarrowClassRepresentatives W 𝒜 →
  SatisfiesHeckeRecursion l St y → HasBoundedForms W M 𝒜 k y →
  ∃ (E : IntermediateField ℚ_[l] (PadicAlgCl l)) (_ : FiniteDimensional ℚ_[l] E) (r : W →* GL (Fin 2) E), Continuous r ∧
    PrimeExponentGaloisCohomology.Lc l W ((algebraMap ℚ_[l] E).comp PadicInt.Coe.ringHom) St r ∧
    (∃ g g' : W, (r ⁅g, g'⁆ : Matrix (Fin 2) (Fin 2) E).trace ≠ 2) ∧
    ∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)), IsFrobeniusAtValuationSubring W g.1 u → IsGoodPrimeAway l St (pu W u) →
      (((r g : Matrix (Fin 2) (Fin 2) E).trace : E) : PadicAlgCl l) = j (y (pu W u))

def EqOfAlmostAllPrimesEq {F ι : Type} [Field F] (y : ι → Ideal (𝓞 F) → Qb) : Prop :=
  ∀ i i', {𝔭 : Ideal (𝓞 F) | 𝔭.IsMaximal ∧ y i 𝔭 ≠ y i' 𝔭}.Finite → y i = y i'

end CompatibleSystemConstruction
end G
end PadicSections

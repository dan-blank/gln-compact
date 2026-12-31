import Mathlib
import AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.LinearCombinations

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace PrimeExponentGaloisCohomology

open Classical Finset NumberField
open RealQuadraticModularity (Fx pu IsFrobeniusAtValuationSubring)
open Module

variable (l : ℕ) [Fact l.Prime]

def IsRealInertDegreeStep (W : Subgroup (HE.GK ℚ)) (c : W) (S : Finset Pf) {W' : Subgroup (HE.GK ℚ)} (h : W' ≤ W) (c' : W') : Prop :=
  c'.1 = c.1 ∧ RealCyclicPrimeChain W W' ∧ Q2 l W' c' ∧ IsSplitPlaceRepresentativeSet l W' S ∧ (∀ v ∈ S, dg W' v = l * dg W v ∧ ∀ v', SO W v v' → SO W' v v') ∧
    ∀ b, ∀ z ∈ H0 l W c S b, rW h z ∈ H0 l W' c' S b ∧ (rW h z = 0 → z = 0)

def Up : Prop := ∀ B₀, ForallBoundedInvariantData l B₀ fun W _ c S iv => ∀ S' U (t : ℕ) (φ : Fin t → W) ψ, IsCyclicStepWithPrimes l W c S iv S' U φ ψ →
  ∃ (W' : Subgroup (HE.GK ℚ)) (h : W' ≤ W) (c' : W'), IsKernelSubgroupWithConjugation l c ψ h c' ∧ IsRealInertDegreeStep l W c S h c'

def IsGaloisQuotientPresentation (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (c : W) (S : Finset Pf) {a d s : ℕ} {Φ : Type} [Group Φ] [TopologicalSpace Φ] (x : PresentationLetter a d s → Φ)
    (π : Φ →* W ⧸ MaximalPrimePowerQuotientKernel l W S) (g : PresentationLetter a d s → W) (u : Fin s → Pf) : Prop :=
  IsPresented l Φ x ∅ ∧ Continuous π ∧ π.range = (CyclotomicCharacterKernel₂ l W).map (QuotientGroup.mk' _) ∧ (∀ y, π (x y) = (g y : W ⧸ MaximalPrimePowerQuotientKernel l W S)) ∧
    (∀ i, (g (Sum.inl i))⁻¹ * (c * g (Sum.inl i) * c) ∈ MaximalPrimePowerQuotientKernel l W S) ∧
    (∀ i, g (Sum.inr (Sum.inl i)) * (c * g (Sum.inr (Sum.inl i)) * c) ∈ MaximalPrimePowerQuotientKernel l W S) ∧
    u.Injective ∧ univ.image u = PlacesAwayFromPrime l S ∧ ∀ v,
      (∀ β, g (Sum.inr (Sum.inr (v, β, true))) = c * g (Sum.inr (Sum.inr (v, β, false))) * c) ∧
      ∃ p i : D W (u v), (p : W) = g (Sum.inr (Sum.inr (v, true, false))) ∧ (i : W) = g (Sum.inr (Sum.inr (v, false, false))) ∧
        IsFrobeniusAtValuationSubring W p.1.1 (u v).1 ∧ i ∈ InertiaInDecomposition W (u v) ∧ ∀ α ∈ ContinuousModPrimeCharacters l (D W (u v)), α p = 0 → α i = 0 → α = 0

def A0 (W : Subgroup (HE.GK ℚ)) (c : W) (S : Finset Pf) : Submodule (ZMod l) (W → ZMod l) := Submodule.span (ZMod l) {f | f ∈ H1 l W c (PlacesOverPrime₄ l S) false ∧ ∀ w ∈ PlacesOverPrime₄ l S, ∀ ξ ∈ ContinuousModPrimeCharacters l (D W w),
  (∀ g ∈ InertiaInDecomposition W w, ξ g = 0) → IsTwistedCoboundary 1 (cup 1 (rs1 W w f) ξ)}

def K0 : Prop := ∀ B₀, ForallBoundedInvariantData l B₀ fun W _ c S iv => (PlacesOverPrime₄ l S).Nonempty ∧
  finrank (ZMod l) (ClassesTrivialAwayFromPrime l W c S true) + #(PlacesAwayFromPrime l S) + 1 = finrank ℚ (Fx W) + #(PlacesOverPrime₄ l S) + finrank (ZMod l) (H0 l W c S false) ∧
  finrank (ZMod l) (ClassesTrivialAwayFromPrime l W c S false) + #(PlacesAwayFromPrime l S) = 1 + #(PlacesOverPrime₄ l S) + finrank (ZMod l) (H0 l W c S true) ∧
  (∀ b, finrank (ZMod l) (H0 l W c S b) + #(PlacesOverPrime₄ l S) ≤ B₀) ∧ finrank (ZMod l) (H1 l W c S false) ≤ B₀ ∧
  finrank (ZMod l) (A0 l W c S) = 1 + finrank (ZMod l) (EverywhereUnramifiedCocycles l W c true) ∧
  (∀ (M : Type) [AddCommGroup M] [Module (ZMod l) M] [Module.Finite (ZMod l) M] (α : ∀ v : Pf, M →ₗ[ZMod l] (D W v → ZMod l)),
    (∀ v ∈ S, ∀ m, α v m ∈ ContinuousModPrimeCharacters l (D W v)) → ∃ (M' : Submodule (ZMod l) M) (χ : M →ₗ[ZMod l] (W → ZMod l)), finrank (ZMod l) M ≤ finrank (ZMod l) M' + B₀ ∧
      ∀ m ∈ M', χ m ∈ H1 l W c S true ∧ ∀ v ∈ S, rs1 W v (χ m) = α v m) ∧
  ∃ S', S ⊆ S' ∧ IsSplitPlaceRepresentativeSet l W S' ∧ HasNoLocallyTrivialClasses l W c S' ∧ #S' ≤ #S + B₀

def H2 : Prop := ∀ B₀, ForallBoundedInvariantData l B₀ fun W _ c S iv => ∀ (b : Bool) (M : Type) [AddCommGroup M] [Module (ZMod l) M] [Module.Finite (ZMod l) M]
  (κ : M →ₗ[ZMod l] (W → W → ZMod l)), (∀ m, IsTwistedTwoCocycle (ty l W b) (κ m) ∧ TwoCochainFactorsThroughQuotient l W S (κ m) ∧ κ m 1 1 = 0) →
  ∃ (M' : Submodule (ZMod l) M) (f : M →ₗ[ZMod l] (W → ZMod l)), finrank (ZMod l) M ≤ finrank (ZMod l) M' + 3 * B₀ ∧
    ∀ m ∈ M', FactorsThroughMaximalQuotient l W S (f m) ∧ dd (ty l W b) (f m) = κ m ∧ (b = true → f m c = 0)

def HasMarkedPresentationData (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (c : W) (T : Finset (Ideal (𝓞 (Fx W)))) : Prop :=
  ∃ (S : Finset Pf) (a d y₀ y₁ : ℕ) (Φ : Type) (_ : Group Φ) (_ : TopologicalSpace Φ) (x : PresentationLetter a d #T → Φ)
    (π : Φ →* W ⧸ MaximalPrimePowerQuotientKernel l W S) (g : PresentationLetter a d #T → W) (u : Fin #T → Pf) (r₀ : Fin y₀ → Φ) (r₁ : Fin y₁ → Φ),
    IsSplitPlaceRepresentativeSet l W S ∧ (∀ v : Pf, IsOffPlaceOrbits W S v ↔ IsPlaceAwayFromPrime l v.1 ∧ pu W v.1 ∉ T) ∧ IsGaloisQuotientPresentation l W c S x π g u ∧ IsMarkedRelationSystem l x r₀ r₁ ∧
    (∀ i, π (r₀ i) = 1) ∧ (∀ j, π (r₁ j) = 1) ∧ a + #T ≤ 1 + y₀ ∧ d + #T ≤ finrank ℚ (Fx W) + y₁

def LA : Prop := l ≠ 2 → ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (c : W) (T : Finset (Ideal (𝓞 (Fx W)))), Q2 l W c → AreMaximalAwayFromPrime l W T →
  (∀ u : Pf, ¬ IsPlaceAwayFromPrime l u.1 ∨ pu W u.1 ∈ T → CyclotomicTrivialOnDecomposition l W u) →
  ∃ (W' : Subgroup (HE.GK ℚ)) (_ : NumberField (Fx W')) (c' : W') (T' : Finset (Ideal (𝓞 (Fx W')))),
    RealCyclicPrimeChain W W' ∧ Q2 l W' c' ∧ (∀ 𝔮', 𝔮' ∈ T' ↔ ∃ u, u ≠ ⊤ ∧ pu W u ∈ T ∧ pu W' u = 𝔮') ∧ #T' = #T ∧ HasMarkedPresentationData l W' c' T'

end PrimeExponentGaloisCohomology
end G
end PadicSections

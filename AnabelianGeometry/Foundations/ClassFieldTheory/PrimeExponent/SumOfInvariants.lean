import Mathlib
import AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.LinearCombinations
import AnabelianGeometry.Foundations.GaloisCohomology.ModTwoClasses.UnramifiedCharacters

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace PrimeExponentGaloisCohomology

open Classical Finset NumberField
open RealQuadraticModularity (Fx pu IsFrobeniusAtValuationSubring)
open Module Submodule

section
variable {l : ℕ} {P G : Type} [AddCommGroup G] [Module (ZMod l) G] {V : P → Type}
  [∀ v, AddCommGroup (V v)] [∀ v, Module (ZMod l) (V v)]
def LocalConditionsSubmodule (r : ∀ v, G →ₗ[ZMod l] V v) (u : ∀ v, V v) (S : Finset P) : Submodule (ZMod l) G :=
  ⨅ (v : P) (_ : v ∉ S), (span (ZMod l) {u v}).comap (r v)
def LocalOrthogonalComplement (B : ∀ v, LinearMap.BilinForm (ZMod l) (V v)) (r : ∀ v, G →ₗ[ZMod l] V v) (u : ∀ v, V v) (S : Finset P) (a : G) :
    Submodule (ZMod l) G := LocalConditionsSubmodule r u S ⊓ ⨅ (v : P) (_ : v ∈ S), LinearMap.ker (B v (r v a) ∘ₗ r v)
end

def r2 {H A : Type} [Group H] (K : Subgroup H) (κ : H → H → A) : K → K → A := fun g h => κ g h

variable (l : ℕ) [Fact l.Prime]

def G2 : Prop := ∀ H : Subgroup (HE.GK ℚ), IsClosed (H : Set (HE.GK ℚ)) → (∀ g : H, om l g.1 = 1) → ∀ a ∈ ContinuousModPrimeCharacters l H, a ≠ 0 → ∀ b ∈ ContinuousModPrimeCharacters l H, (IsTwistedCoboundary 1 (cup 1 b a) ↔ ∃ v, IsCorestrictionOnKernel l a v b)

def G3 : Prop := ∀ H : Subgroup (HE.GK ℚ), IsClosed (H : Set (HE.GK ℚ)) → (∀ g : H, om l g.1 = 1) → ∀ a ∈ ContinuousModPrimeCharacters l H, a ≠ 0 → ∀ K : Subgroup H, (∀ g, g ∈ K ↔ a g = 0) →
  ∀ κ : H → H → ZMod l, IsTwistedTwoCocycle 1 κ → IsTwistedCoboundary 1 (r2 K κ) → ∃ b ∈ ContinuousModPrimeCharacters l H, IsTwistedCoboundary 1 (κ - cup 1 b a)

def Lo : Prop := l ≠ 2 → ∀ H : Subgroup (HE.GK ℚ), IsClosed (H : Set (HE.GK ℚ)) → (∀ g : H, om l g.1 = 1) → ∀ n : ℕ,
  (∀ K : Subgroup H, IsOpen (K : Set H) → finrank (ZMod l) (ContinuousModPrimeCharacters l K) = 2 + n * K.index) →
  (∃ j : (H → H → ZMod l) →ₗ[ZMod l] ZMod l, DetectsTwoCoboundaries j) ∧ ∀ a ∈ ContinuousModPrimeCharacters l H, a ≠ 0 → ∀ K : Subgroup H, (∀ g, g ∈ K ↔ a g = 0) →
    (∃ b ∈ ContinuousModPrimeCharacters l H, ¬ IsTwistedCoboundary 1 (cup 1 a b)) ∧ ∀ κ : H → H → ZMod l, IsTwistedTwoCocycle 1 κ → IsTwistedCoboundary 1 (r2 K κ)

def IsOrbitRepresentativeCover (W : Subgroup (HE.GK ℚ)) (S₁ S : Finset Pf) : Prop :=
  (∀ v ∈ S, ∀ v' ∈ S, SO W v v' → v = v') ∧ ∀ u : Pf, ¬ IsPlaceAwayFromPrime l u.1 ∨ u ∈ S₁ → ¬ IsOffPlaceOrbits W S u
def CocyclesUnramifiedOutside (W : Subgroup (HE.GK ℚ)) (S : Finset Pf) : Submodule (ZMod l) (W → ZMod l) :=
  span (ZMod l) {f | f ∈ Z1 (ty l W true) ∧ ∀ u, IsOffPlaceOrbits W S u → ∀ g ∈ InertiaInDecomposition W u, f g = 0}

def A1 : Prop := ∀ (P G : Type) [AddCommGroup G] [Module (ZMod l) G] (V : P → Type) [∀ v, AddCommGroup (V v)]
  [∀ v, Module (ZMod l) (V v)] [∀ v, Module.Finite (ZMod l) (V v)] (B : ∀ v, LinearMap.BilinForm (ZMod l) (V v))
  (r : ∀ v, G →ₗ[ZMod l] V v) (u : ∀ v, V v) (S₁ : Finset P), (∀ v, (B v).IsAlt ∧ (B v).Nondegenerate ∧ Nontrivial (V v)) →
  (∀ v ∉ S₁, u v ≠ 0 ∧ finrank (ZMod l) (V v) = 2) →
  (∀ S ⊇ S₁, Module.Finite (ZMod l) (LocalConditionsSubmodule r u S) ∧ 2 * finrank (ZMod l) (LocalConditionsSubmodule r u S) = ∑ v ∈ S, finrank (ZMod l) (V v)) →
  (∀ S ⊇ S₁, ∀ S' ⊇ S, ∀ φ : LocalConditionsSubmodule r u S →ₗ[ZMod l] ZMod l, φ ≠ 0 →
    ∃ v ∉ S', ∃ t : ZMod l, t ≠ 0 ∧ ∀ g : LocalConditionsSubmodule r u S, r v g = (t * φ g) • u v) →
  (∀ a : G, a ≠ 0 → ∃ S₂ : Finset P, ∀ S ⊇ S₁ ∪ S₂, a ∈ LocalConditionsSubmodule r u S ∧
    finrank (ZMod l) (LocalConditionsSubmodule r u S) + 1 ≤ finrank (ZMod l) (LocalOrthogonalComplement B r u S a) + #{v ∈ S | r v a ≠ 0}) →
  (∀ (S : Finset P) (α : ∀ v, V v), ∃ g, ∀ v ∈ S, r v g = α v) ∧
  (∀ a : G, a ≠ 0 → ∃ S₂ : Finset P, ∀ S ⊇ S₁ ∪ S₂,
    finrank (ZMod l) (LocalConditionsSubmodule r u S) + 1 = finrank (ZMod l) (LocalOrthogonalComplement B r u S a) + #{v ∈ S | r v a ≠ 0}) ∧
  ∀ S ⊇ S₁, ∀ a ∈ LocalConditionsSubmodule r u S, ∀ v ∉ S, ∀ b : G, (∀ v', v' ≠ v → B v' (r v' a) (r v' b) = 0) → B v (r v a) (r v b) = 0

def A2 : Prop := ∀ (P G : Type) [AddCommGroup G] [Module (ZMod l) G] (V : P → Type) [∀ v, AddCommGroup (V v)]
  [∀ v, Module (ZMod l) (V v)] [∀ v, Module.Finite (ZMod l) (V v)] (B : ∀ v, LinearMap.BilinForm (ZMod l) (V v))
  (r : ∀ v, G →ₗ[ZMod l] V v) (u : ∀ v, V v) (S₁ : Finset P), (∀ v, (B v).IsAlt ∧ (B v).Nondegenerate ∧ Nontrivial (V v)) →
  (∀ v ∉ S₁, u v ≠ 0 ∧ finrank (ZMod l) (V v) = 2) →
  (∀ S ⊇ S₁, Module.Finite (ZMod l) (LocalConditionsSubmodule r u S) ∧ 2 * finrank (ZMod l) (LocalConditionsSubmodule r u S) = ∑ v ∈ S, finrank (ZMod l) (V v)) →
  (∀ S ⊇ S₁, ∀ S' ⊇ S, ∀ φ : LocalConditionsSubmodule r u S →ₗ[ZMod l] ZMod l, φ ≠ 0 →
    ∃ v ∉ S', ∃ t : ZMod l, t ≠ 0 ∧ ∀ g : LocalConditionsSubmodule r u S, r v g = (t * φ g) • u v) →
  ∀ c : P → ZMod l, (∀ S ⊇ S₁, ∀ a ∈ LocalConditionsSubmodule r u S, ∀ v ∉ S, r v a ≠ 0 → c v ≠ 0) →
  (∀ S ⊇ S₁, ∀ g ∈ LocalConditionsSubmodule r u S, ∀ g' ∈ LocalConditionsSubmodule r u S, ∑ v ∈ S, c v * B v (r v g) (r v g') = 0) →
  (∀ v, c v ≠ 0) ∧ ∀ S ⊇ S₁, ∀ α : ∀ v, V v,
    (∀ g ∈ LocalConditionsSubmodule r u S, ∑ v ∈ S, c v * B v (α v) (r v g) = 0) ↔ ∃ g ∈ LocalConditionsSubmodule r u S, ∀ v ∈ S, α v = r v g

def Bd : Prop := l ≠ 2 → ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)], IsOpen (W : Set (HE.GK ℚ)) → (∀ g : W, om l g.1 = 1) → ∀ S (κ : W → W → ZMod l), IsOrbitRepresentativeCover l W ∅ S → CocyclesUnramifiedOutside l W S ⊓ VanishingOnDecompositionGroups l W S = ⊥ → IsTwistedTwoCocycle 1 κ → TwoCochainFactorsThroughQuotient l W S κ →
  (∀ v ∈ S, IsTwistedCoboundary 1 (rs W v κ)) → ∃ f, FactorsThroughMaximalQuotient l W S f ∧ κ = dd 1 f

end PrimeExponentGaloisCohomology
end G
end PadicSections

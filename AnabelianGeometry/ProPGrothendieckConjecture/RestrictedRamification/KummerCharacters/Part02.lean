import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusExistence
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusPowers
import AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CharactersAndWeights.FrobeniusData

noncomputable section
namespace ProPGrothendieck.RestrictedRamification
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
section
variable {p m : ℕ} [Fact p.Prime] {K N : Type} [Field K] [NumberField K] [Field N] [Algebra K N] [IsAlgClosure K N]
variable (m) in
def ContainsInertiaOutside (V : Subgroup (N ≃ₐ[K] N)) : Prop := ∀ q : Ideal (𝓞 N), q.IsMaximal → (m : 𝓞 N) ∉ q → q.inertia (N ≃ₐ[K] N) ≤ V
variable (rm : ReciprocityAllExponents) (rg : IdealsRepresentElements) (p2 : p ≠ 2) (pm : p ∣ m) (m0 : m ≠ 0) (z : ∃ ζ : K, IsPrimitiveRoot ζ p) {φ ω l : (N ≃ₐ[K] N) →* Multiplicative (ZMod p)} (oφ : φ ∈ ContinuousCharactersModN p _) (oω : ω ∈ ContinuousCharactersModN p _) (ol : l ∈ ContinuousCharactersModN p _)
  (uφ : ContainsInertiaOutside m φ.ker) (uω : ContainsInertiaOutside m ω.ker) (ul : ContainsInertiaOutside m l.ker) {a b t : N ≃ₐ[K] N} (a1 : φ a ≠ 1) (a2 : ω a = 1) (t1 : φ t = 1) (t2 : ω t ≠ 1) (b2 : ω b = 1) {Q : (N → N) → Prop}
  (hQ : ∀ (L : Type) [Field L] [NumberField L] [Algebra L N] [IsAlgClosure L N], (∀ g ∈ φ.ker ⊓ ω.ker, ∀ y, g (algebraMap L N y) = algebraMap L N y) → ∀ j, ∀ ψ ∈ ContinuousCharactersModN (p ^ j) (N ≃ₐ[L] N), ∀ d, Fd m ψ d → ∀ g : N ≃ₐ[L] N, Q g → ψ g = 1)
include rm rg p2 pm m0 z oφ oω ol uφ ul a1 a2 t1 t2 b2 hQ
end
end ProPGrothendieck.RestrictedRamification

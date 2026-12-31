import AnabelianGeometry.Foundations.GaloisRepresentations.UnitRoots.KummerElement
import AnabelianGeometry.Foundations.Statements.Places.SmallerCurve

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences
namespace UnitRootSeriesOnCovers

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]

variable (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) (X Y : Cv K) (C : Subgroup (HE.GK K × HE.GK K))
def ExistsCurvePairRepresentation (y : HE.Cl K) (m b f x₁ x₂ : ℕ) (u : HE.Cl K) : Prop := ∃ (X' Y' : Cv K) (a c : ℕ) (ρ : Y'.G →* _) (t : HE.GK K → EllAdicAlgClosure l) (α φ : HE.Cl K), f ∣ a ∧
  IsConstantFieldExtension₃ p X a X' ∧ IsConstantFieldExtension₃ p Y a Y' ∧ Rx p l Y' y θ (l ^ b) x₁ x₂ ρ ∧ (∀ g (g' : Y'.G), (g, g'.1) ∈ C → t g = (ρ g').val.trace) ∧ IsUnitRootKummerElement₂ p l 𝒪 r₀ X' a t α ∧
  Nat.Coprime c m ∧ φ ^ m = u ∧ φ ≠ 0 ∧ (α ^ ((p ^ f - 1) / m) * φ) ^ c ∈ ConstantFieldCompositum₄ p X
def IsFiniteExceptionalPlaceSet (S : Set (ValuationSubring X.F)) (B : ℕ) : Prop := S.Finite ∧ X.S ⊆ insert ⊤ S ∧ ∀ r e b f x₁ x₂ y, r.Prime → B < r → IsNonconstantExceptionalUnit p Y y → ZerosHavePrimePowerOrder l Y y → Lvl p l (r ^ e) b f x₁ x₂ →
  ∃ u : (HE.Cl K)ˣ, IsSUnitOnCurve X S u ∧ ExistsCurvePairRepresentation p l 𝒪 r₀ θ X Y C y (r ^ e) b f x₁ x₂ u ∧ ∀ u' : (HE.Cl K)ˣ, (u' : HE.Cl K) ∈ X.F →
    ExistsCurvePairRepresentation p l 𝒪 r₀ θ X Y C y (r ^ e) b f x₁ x₂ u' → IsPowerInSubfield X.F (r ^ e) (u / u')
def P2 : Prop := ForallPlaceCurvePairData fun p l _ _ _ _ _ 𝒪 r₀ θ X Y C a => ∃ S B, 6 * l * p ^ (2 * a) ≤ B ∧ IsFiniteExceptionalPlaceSet p l 𝒪 r₀ θ X Y C S B

end UnitRootSeriesOnCovers
end AffineCurveCorrespondences
end G
end PadicSections

end

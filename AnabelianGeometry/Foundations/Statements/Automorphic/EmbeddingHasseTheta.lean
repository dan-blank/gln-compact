import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleSystems.TraceIntegrality
noncomputable section
open Classical NumberField TensorProduct
namespace PadicSections.G.QuaternionEmbeddingHasseTheta
open RealQuadraticModularity (Qb)
open RealQuadraticModularity (Fx)
open CompatibleSystemConstruction (IntegralParamQuaternionAlgebra HarmonicPolynomials pk nr ch dm IsTotallyDefinite)
instance instFactPrimeValNat_anabelianGeometry (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
abbrev FiniteAdeles₁₀ (F : Type) [Field F] := F ⊗[ℤ] (∀ p : Nat.Primes, ℤ_[p.1])
section A
variable {F : Type} [Field F] [NumberField F]
def up (c : 𝓞 F) : FiniteAdeles₁₀ F := algebraMap F _ (c : F)
def IntegralFiniteAdeles₇ (F : Type) [Field F] [NumberField F] : Subring (FiniteAdeles₁₀ F) := Subring.closure (Set.range (up (F := F)) ∪ Set.range fun z => (1 : F) ⊗ₜ[ℤ] z)
def ih (𝔫 : Ideal (𝓞 F)) : AddSubgroup (FiniteAdeles₁₀ F) := AddSubgroup.closure {x | ∃ c ∈ 𝔫, ∃ z ∈ IntegralFiniteAdeles₇ F, x = up c * z}
variable (a b : 𝓞 F)
end A
def IsCyclicStep₂ (W W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] [NumberField (Fx W')] (i : 𝓞 (Fx W) →+* 𝓞 (Fx W')) : Prop := TwoAdicTraceWeights.IsOpenContainingConjugations W ∧ TwoAdicTraceWeights.IsOpenContainingConjugations W' ∧
  W' ≤ W ∧ (W'.subgroupOf W).Normal ∧ (W'.relIndex W).Prime ∧ ∀ c, ((i c : Fx W') : HE.Cl ℚ) = ((c : Fx W) : HE.Cl ℚ)
def IsBaseChangeOfHeckeRoots {F F' R : Type} [Field F] [Field F'] [NumberField F] [NumberField F'] [CommRing R] (i : 𝓞 F →+* 𝓞 F') (N' : ℕ)
    (y : Ideal (𝓞 F) → R) (y' : Ideal (𝓞 F') → R) : Prop := ∀ 𝔭' : Ideal (𝓞 F'), 𝔭'.IsMaximal → (N' : 𝓞 F') ∉ 𝔭' → ∃ (α β : R) (f : ℕ),
  α + β = y (𝔭'.comap i) ∧ α * β = Ideal.absNorm (𝔭'.comap i) ∧ Ideal.absNorm 𝔭' = Ideal.absNorm (𝔭'.comap i) ^ f ∧ y' 𝔭' = α ^ f + β ^ f
end PadicSections.G.QuaternionEmbeddingHasseTheta

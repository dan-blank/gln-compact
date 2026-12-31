import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleSystems.TraceIntegrality
noncomputable section
open Classical NumberField TensorProduct
namespace PadicSections.G.QuaternionEmbeddingHasseTheta
open RealQuadraticModularity (Qb)
section Q
variable {E : Type} [CommRing E] {a b : E}
abbrev StandardQuaternionAlgebra (a b : E) := QuaternionAlgebra E a 0 b
def mp {E' : Type} [CommRing E'] {a' b' : E'} (f : E → E') (x : StandardQuaternionAlgebra a b) : StandardQuaternionAlgebra a' b' := ⟨f x.re, f x.imI, f x.imJ, f x.imK⟩
def HasQuaternionCoordinatesIn (Λ : Set E) (x : StandardQuaternionAlgebra a b) : Prop := x.re ∈ Λ ∧ x.imI ∈ Λ ∧ x.imJ ∈ Λ ∧ x.imK ∈ Λ
def IntegralQuaternionUnits (O : Subring E) : Set (StandardQuaternionAlgebra a b)ˣ := {x | HasQuaternionCoordinatesIn O x.1 ∧ HasQuaternionCoordinatesIn O (x⁻¹).1}
end Q
open RealQuadraticModularity (Fx)
open CompatibleSystemConstruction (IntegralParamQuaternionAlgebra HarmonicPolynomials pk nr ch dm IsTotallyDefinite)
instance instFactPrimeValNat_anabelianGeometry (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
abbrev FiniteAdeles₁₀ (F : Type) [Field F] := F ⊗[ℤ] (∀ p : Nat.Primes, ℤ_[p.1])
section A
variable {F : Type} [Field F] [NumberField F]
def up (c : 𝓞 F) : FiniteAdeles₁₀ F := algebraMap F _ (c : F)
def IntegralFiniteAdeles₇ (F : Type) [Field F] [NumberField F] : Subring (FiniteAdeles₁₀ F) := Subring.closure (Set.range (up (F := F)) ∪ Set.range fun z => (1 : F) ⊗ₜ[ℤ] z)
def ih (𝔫 : Ideal (𝓞 F)) : AddSubgroup (FiniteAdeles₁₀ F) := AddSubgroup.closure {x | ∃ c ∈ 𝔫, ∃ z ∈ IntegralFiniteAdeles₇ F, x = up c * z}
abbrev FiniteAdelicQuaternionUnits (a b : 𝓞 F) := (StandardQuaternionAlgebra (up a) (up b))ˣ
variable (a b : 𝓞 F)
def QuaternionPrincipalCongruenceSubgroup (N : ℕ) : Subgroup (FiniteAdelicQuaternionUnits a b) := Subgroup.closure {x | x ∈ IntegralQuaternionUnits (IntegralFiniteAdeles₇ F) ∧ HasQuaternionCoordinatesIn (ih (Ideal.span {(N : 𝓞 F)})) (x.1 - 1)}
def HarmonicQuaternionicForms (U : Subgroup (FiniteAdelicQuaternionUnits a b)) (k : HilbertQuasimodularForms.T F → ℕ) (e : FiniteAdelicQuaternionUnits a b → IntegralParamQuaternionAlgebra a b → ℂ) : Prop := ∀ g, e g ∈ HarmonicPolynomials a b k ∧ (∀ u ∈ U, e (g * u) = e g) ∧
  ∀ (γ ξ : IntegralParamQuaternionAlgebra a b) (g' : FiniteAdelicQuaternionUnits a b), g'.1 = mp (algebraMap F _) γ * g.1 → e g' (γ * ξ) = pk k (nr γ) * e g ξ
def CosetSumOperator₂ (U : Subgroup (FiniteAdelicQuaternionUnits a b)) (Ω : Set (FiniteAdelicQuaternionUnits a b)) (e : FiniteAdelicQuaternionUnits a b → IntegralParamQuaternionAlgebra a b → ℂ) : FiniteAdelicQuaternionUnits a b → IntegralParamQuaternionAlgebra a b → ℂ :=
  fun g => ∑ᶠ c ∈ {c : FiniteAdelicQuaternionUnits a b ⧸ U | c.out ∈ Ω}, e (g * c.out)
def HeckeSetAtPrime (N : ℕ) (𝔭 : Ideal (𝓞 F)) : Set (FiniteAdelicQuaternionUnits a b) := {x | HasQuaternionCoordinatesIn (ih (Ideal.span {(N : 𝓞 F)})) (x.1 - 1) ∧
  ∀ z, z ∈ ih 𝔭 ↔ ∃ c ∈ IntegralFiniteAdeles₇ F, z = (x.1 * star x.1).re * c}
end A
def IsQuaternionFormSystem (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (a b : 𝓞 (Fx W)) (N : ℕ) (k : HilbertQuasimodularForms.T (Fx W) → ℕ) (y : Ideal (𝓞 (Fx W)) → Qb) : Prop :=
  k ≠ 0 ∧ RealQuadraticModularity.IsMultiplicativeSystem W N y ∧ (∀ 𝔫, ((y 𝔫 : Qb) : ℂ).im = 0) ∧ ∃ e ≠ 0, HarmonicQuaternionicForms a b (QuaternionPrincipalCongruenceSubgroup a b N) k e ∧
    (∀ (g g' : FiniteAdelicQuaternionUnits a b) (z : FiniteAdeles₁₀ (Fx W)), g'.1 = z • g.1 → e g' = e g) ∧
    ∀ 𝔭 : Ideal (𝓞 (Fx W)), 𝔭.IsMaximal → (N : 𝓞 (Fx W)) ∉ 𝔭 → CosetSumOperator₂ a b (QuaternionPrincipalCongruenceSubgroup a b N) (HeckeSetAtPrime a b N 𝔭) e = ((y 𝔭 : Qb) : ℂ) • e
def IsCyclicStep₂ (W W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] [NumberField (Fx W')] (i : 𝓞 (Fx W) →+* 𝓞 (Fx W')) : Prop := TwoAdicTraceWeights.IsOpenContainingConjugations W ∧ TwoAdicTraceWeights.IsOpenContainingConjugations W' ∧
  W' ≤ W ∧ (W'.subgroupOf W).Normal ∧ (W'.relIndex W).Prime ∧ ∀ c, ((i c : Fx W') : HE.Cl ℚ) = ((c : Fx W) : HE.Cl ℚ)
def IsBaseChangeOfHeckeRoots {F F' R : Type} [Field F] [Field F'] [NumberField F] [NumberField F'] [CommRing R] (i : 𝓞 F →+* 𝓞 F') (N' : ℕ)
    (y : Ideal (𝓞 F) → R) (y' : Ideal (𝓞 F') → R) : Prop := ∀ 𝔭' : Ideal (𝓞 F'), 𝔭'.IsMaximal → (N' : 𝓞 F') ∉ 𝔭' → ∃ (α β : R) (f : ℕ),
  α + β = y (𝔭'.comap i) ∧ α * β = Ideal.absNorm (𝔭'.comap i) ∧ Ideal.absNorm 𝔭' = Ideal.absNorm (𝔭'.comap i) ^ f ∧ y' 𝔭' = α ^ f + β ^ f
end PadicSections.G.QuaternionEmbeddingHasseTheta

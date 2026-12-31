import Mathlib
import AnabelianGeometry.Foundations.Statements.Automorphic.EmbeddingHasseTheta
import AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleSystems.NarrowClasses
import AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.OrderTwoCharacter
set_option linter.unusedVariables false
noncomputable section
namespace PadicSections.G.AutomorphicCongruenceStatements
open Classical NumberField Finset
open RealQuadraticModularity (Fx Qb)
open CompatibleSystemConstruction (FinitePrime₆ IntegralParamQuaternionAlgebra nr HarmonicPolynomials pk dm IsTotallyDefinite IsDefiniteRamifiedExactlyAt₂ IsUnitActionWithContent ExistsUnitAction Tr IsScalarCongruentOne GoodPrimeSet IsGoodPrimeAway SatisfiesHeckeRecursion ListsSphereCarriers B1 B3 IsEigenvalueFamily₂ HasIntegralCoordinates₂ CoordinatesOrderAtLeast ct)
open QuaternionEmbeddingHasseTheta (FiniteAdeles₁₀ up IntegralFiniteAdeles₇ ih FiniteAdelicQuaternionUnits QuaternionPrincipalCongruenceSubgroup HeckeSetAtPrime IsQuaternionFormSystem mp HasQuaternionCoordinatesIn)
section
variable {F : Type} [Field F] [NumberField F] {a b : 𝓞 F}
def IsCongruentAtPrimesOfModulus (m : ℕ) (γ : (IntegralParamQuaternionAlgebra a b)ˣ) (g : FiniteAdelicQuaternionUnits a b) : Prop := ∃ t : ℕ, t.Coprime m ∧
  HasQuaternionCoordinatesIn (ih (Ideal.span {(m : 𝓞 F)})) ((t : FiniteAdeles₁₀ F) • (mp (algebraMap F (FiniteAdeles₁₀ F)) (γ⁻¹).1 * g.1 - 1))
variable {V : Type} [MulAction (IntegralParamQuaternionAlgebra a b)ˣ V] (d : V → V → Ideal (𝓞 F))
def IsVertexTranslate (N : ℕ) (x : V) (v : FiniteAdelicQuaternionUnits a b → V) : Prop := v 1 = x ∧
  (∀ g (γ : (IntegralParamQuaternionAlgebra a b)ˣ) (m : ℕ) (𝔭 : FinitePrime₆ F), N ∣ m → m ≠ 0 → IsCongruentAtPrimesOfModulus m γ g → (m : 𝓞 F) ∈ 𝔭.asIdeal → ¬ 𝔭.asIdeal ∣ d (v g) (γ • x)) ∧
  ∀ g g', (∀ γ : (IntegralParamQuaternionAlgebra a b)ˣ, g'.1 = mp (algebraMap F (FiniteAdeles₁₀ F)) γ.1 * g.1 → v g' = γ • v g) ∧ (g' ∈ QuaternionPrincipalCongruenceSubgroup a b N → v (g * g') = v g) ∧
    ∀ z : FiniteAdeles₁₀ F, g'.1 = z • g.1 → v g' = v g
def IsGoodVertexWeight (P : Set (FinitePrime₆ F)) (w : FinitePrime₆ F → V → V → IntegralParamQuaternionAlgebra a b → ℤ) (N : ℕ) (x : V) : Prop := N ≠ 0 ∧ 2 * a * b ∣ (N : 𝓞 F) ∧ ∀ 𝔭 : FinitePrime₆ F,
  (𝔭 ∉ P → (N : 𝓞 F) ∈ 𝔭.asIdeal) ∧ (𝔭 ∈ P → ∀ (γ : (IntegralParamQuaternionAlgebra a b)ˣ) (m : ℤ), (m ≤ w 𝔭 x x γ.1 → CoordinatesOrderAtLeast 𝔭 (m - CompatibleSystemConstruction.od 𝔭 (N : F)) γ.1) ∧
    (CoordinatesOrderAtLeast 𝔭 m γ.1 → m - CompatibleSystemConstruction.od 𝔭 (N : F) ≤ w 𝔭 x x γ.1))
end
def Z1 : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ (x : FiniteAdeles₁₀ F) (m : ℕ), m ≠ 0 → (∃ c : F, ∃ z ∈ IntegralFiniteAdeles₇ F, x = algebraMap F _ c + m * z) ∧
    ∃ t : ℕ, t ≠ 0 ∧ t * x ∈ IntegralFiniteAdeles₇ F) ∧ (∀ (𝔫 : Ideal (𝓞 F)) (c : F), algebraMap F (FiniteAdeles₁₀ F) c ∈ ih 𝔫 ↔ ∃ c' ∈ 𝔫, c = c') ∧
  (∀ x ∈ IntegralFiniteAdeles₇ F, (∀ 𝔭 : Ideal (𝓞 F), 𝔭.IsMaximal → x ∉ ih 𝔭) → ∃ y ∈ IntegralFiniteAdeles₇ F, x * y = 1) ∧
  ∀ 𝔫 𝔪 : Ideal (𝓞 F), 𝔫 ≠ ⊥ → IsCoprime 𝔫 𝔪 → ∃ t : (FiniteAdeles₁₀ F)ˣ, t.1 - 1 ∈ ih 𝔪 ∧ ∀ z, z ∈ ih 𝔫 ↔ ∃ c ∈ IntegralFiniteAdeles₇ F, z = t.1 * c
def V1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F) (V : Type) [MulAction (IntegralParamQuaternionAlgebra a b)ˣ V] (d : V → V → Ideal (𝓞 F)) (o : V) (w : FinitePrime₆ F → V → V → IntegralParamQuaternionAlgebra a b → ℤ) (n : FinitePrime₆ F → V → ℤ) (P : Set (FinitePrime₆ F)) (N : ℕ) (x : V), IsTotallyDefinite a b → IsUnitActionWithContent P d o w n → IsGoodVertexWeight P w N x → ∃ v : FiniteAdelicQuaternionUnits a b → V, IsVertexTranslate d N x v
def V2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F) (V : Type) [MulAction (IntegralParamQuaternionAlgebra a b)ˣ V] (d : V → V → Ideal (𝓞 F)) (o : V) (w : FinitePrime₆ F → V → V → IntegralParamQuaternionAlgebra a b → ℤ) (n : FinitePrime₆ F → V → ℤ) (P : Set (FinitePrime₆ F)) (N : ℕ) (x : V) (v : FiniteAdelicQuaternionUnits a b → V), IsTotallyDefinite a b → IsUnitActionWithContent P d o w n → IsGoodVertexWeight P w N x → IsVertexTranslate d N x v →
  (∀ g g', IsCongruentAtPrimesOfModulus N 1 (g⁻¹ * g') → v g = v g' → ∃ u ∈ QuaternionPrincipalCongruenceSubgroup a b N, ∃ z : FiniteAdeles₁₀ F, g'.1 = z • (g * u).1) ∧
  ∀ g (𝔭 : Ideal (𝓞 F)), 𝔭.IsMaximal → (N : 𝓞 F) ∉ 𝔭 →
    Set.BijOn (fun c : FiniteAdelicQuaternionUnits a b ⧸ QuaternionPrincipalCongruenceSubgroup a b N => v (g * c.out)) {c | c.out ∈ HeckeSetAtPrime a b N 𝔭} {x' | d (v g) x' = 𝔭}
variable (l : ℕ) [Fact l.Prime]
end PadicSections.G.AutomorphicCongruenceStatements

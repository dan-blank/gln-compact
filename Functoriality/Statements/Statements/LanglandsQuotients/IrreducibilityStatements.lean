import Functoriality.Statements.Statements.LanglandsQuotients.UnitaryConstituents
open NumberField Matrix Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification (PrincipalSeriesSubmodule₂)
open AutomorphicRepresentation (prods)
open AutomorphicRepComparison (Fa IsIrreducibleAdelicSubquotient InducedModuleAdmissible HasDeterminantExponent IsAdelicLieCompactSubmodule)
open RamanujanSelberg (GK Pl)
open LocalHarmonicAnalysis.Lr.P (InducedFromLeviSubmodule tn E)
section defs
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def HasUniqueMaximalSubmodule (P : Submodule ℂ (GLFunction n 𝕜)) : Prop := ∃ R < P, IsGK R ∧ ∀ N < P, IsGK N → N ≤ R
def Simp (P : Submodule ℂ (GLFunction n 𝕜)) : Prop := P ≠ ⊥ ∧ ∀ N ≤ P, IsGK N → N = ⊥ ∨ N = P
def IsSimpleUnderOperators {X : Type} [AddCommGroup X] [Module ℂ X] (V : Submodule ℂ X) (𝒪 : Set (X →ₗ[ℂ] X)) : Prop :=
  V ≠ ⊥ ∧ (∀ a ∈ 𝒪, ∀ x ∈ V, a x ∈ V) ∧ (∀ U ≤ V, (∀ a ∈ 𝒪, ∀ x ∈ U, a x ∈ U) → U = ⊥ ∨ U = V) ∧
  ∀ T : X →ₗ[ℂ] X, (∀ x ∈ V, T x ∈ V ∧ ∀ a ∈ 𝒪, T (a x) = a (T x)) → ∃ c : ℂ, ∀ x ∈ V, T x = c • x
def inVar {r : ℕ} {H : Fin r → Type} (i : Fin r) (a : (H i → ℂ) →ₗ[ℂ] (H i → ℂ)) : ((∀ i, H i) → ℂ) →ₗ[ℂ] ((∀ i, H i) → ℂ) :=
  LinearMap.pi fun l => LinearMap.proj (l i) ∘ₗ a ∘ₗ LinearMap.funLeft ℂ ℂ (Function.update l i)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} (π : ∀ i, Cusp K (Fin (m i)))
end defs
def TensorProductSimple : Prop := ∀ (r : ℕ) (H : Fin r → Type) (V : ∀ i, Submodule ℂ (H i → ℂ)) (𝒪 : ∀ i, Set ((H i → ℂ) →ₗ[ℂ] (H i → ℂ))),
  (∀ i, IsSimpleUnderOperators (V i) (𝒪 i)) → IsSimpleUnderOperators (prods fun i => (V i : Set (H i → ℂ))) {b | ∃ i, ∃ a ∈ 𝒪 i, b = inVar i a}
def ComplexUniqueMaximalSubmodule : Prop := ∀ (n : ℕ) (a : Fin n → ℤ × ℂ), (∀ i j, i < j → (a j).2.re < (a i).2.re + 1) →
  HasUniqueMaximalSubmodule (PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2)
def RealUniqueMaximalSubmodule (n : ℕ) (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Prop := ∀ (β : SymplecticTransfer.Blocks n) a ε, Card β a → Finset.univ.val.map a = φ →
  HasUniqueMaximalSubmodule (realStandardModule β a ε)
end InducedModule

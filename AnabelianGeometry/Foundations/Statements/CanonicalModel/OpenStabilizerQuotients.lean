import Mathlib
import AnabelianGeometry.Foundations.Statements.CanonicalModel.GaussRingDivisors
import AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.OrderTwoCharacter
import AnabelianGeometry.Foundations.GaloisCohomology.ModTwoClasses.UnramifiedCharacters
noncomputable section
open Classical UpperHalfPlane Topology
open scoped MatrixGroups
namespace PadicSections.G.ShimuraCanonicalModel
open PadicSections.B PadicSections.Fuchs
open ArtinSchreierPicard (Val)
namespace ShimuraDatum
variable {G M : Type} [Group G] [Field M] [Algebra ℂ M] (S : ShimuraDatum G) (X : MeromorphicFunctionField₂ M)
def HasBoundedPoleAtOrbit (N : ℕ+) (n : ℕ) (y : G) (z : ℍ) (a : M) : Prop := a ∈ X.K (S.ComponentFuchsianGroup N y) ∧ ∀ w k, X.HasMeromorphicOrderAt a w k → -(n : ℤ) ≤ k ∧ (k < 0 → S.LevelEquivalent N z y w y)
def BoundedPoleValueVectors (N : ℕ+) (n : ℕ) (y : G) {m : ℕ} (z : Fin (m + 1) → ℍ) : Set (Fin m → ℂ) := {v | ∃ a, S.HasBoundedPoleAtOrbit X N n y (z 0) a ∧ ∀ i, X.HasMeromorphicValueAt a (z i.succ) (v i)}
def IsPointConfigurationOnComponent (N : ℕ+) {m : ℕ} (h : Fin (m + 1) → ℍ) (x : Fin (m + 1) → G) (y : G) (z : Fin (m + 1) → ℍ) : Prop :=
  (∀ i, S.LevelEquivalent N (z i) y (h i) (x i)) ∧ ∀ i : Fin m, ¬ S.LevelEquivalent N (z 0) y (z i.succ) y
def Bd (ν : ℕ+ → ℕ) : Prop := ∀ N y g, IsGenus ℂ (X.K (S.ComponentFuchsianGroup N y)) g → 2 * g ≤ ν N
def G0 (ν : ℕ+ → ℕ) (h : ℍ) (σ : AbsoluteGaloisGroupRationals) (r : G) : Prop := σ ∈ S.W h ∧ r ∈ S.StabilizerCentralizer h ∧ ∀ N (m : ℕ) (x : Fin (m + 1) → G) y z, S.IsPointConfigurationOnComponent N (fun _ => h) x y z →
  ∃ y' z', S.IsPointConfigurationOnComponent N (fun _ => h) (fun i => r * x i) y' z' ∧ ∀ n, ν N ≤ n → ∀ v : Fin m → Qb, (fun i => (v i : ℂ)) ∈ S.BoundedPoleValueVectors X N n y z → (fun i => (σ (v i) : ℂ)) ∈ S.BoundedPoleValueVectors X N n y' z'
end ShimuraDatum
def IsPlaceOfUpperHalfPlanePoint {M : Type} [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) {Γ : Subgroup SL(2, ℝ)} (z : ℍ) (P : HPlace ℂ (X.K Γ)) : Prop := ∀ a c, Val P a c ↔ X.HasMeromorphicValueAt a.1 z c
def T1 : Prop := ∀ (M : Type) [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) Γ, Fr Γ → IsFunField ℂ (X.K Γ) ∧ Infinite Γ ∧ ∃ P : ℍ → HPlace ℂ (X.K Γ), Function.Surjective P ∧ ∀ z, (∀ Q, IsPlaceOfUpperHalfPlanePoint X z Q ↔ Q = P z) ∧
  (∀ z', P z = P z' ↔ ∃ γ ∈ Γ, γ • z = z') ∧ ∀ a, (IsUnif (P z) a ↔ X.HasMeromorphicOrderAt a.1 z 1) ∧ ∀ n : ℕ,
    (a ∈ LSp (Finsupp.single (P z) (n : ℤ)) ↔ ∀ w k, X.HasMeromorphicOrderAt a.1 w k → -(n : ℤ) ≤ k ∧ (k < 0 → ∃ γ ∈ Γ, γ • z = w))
def T2 : Prop := ∀ (M : Type) [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) Γ Γ' (h : X.K Γ ≤ X.K Γ'), Fr Γ → Fr Γ' → Γ' ≤ Γ ∧ Γ'.relIndex Γ ≠ 0 ∧ dg (IntermediateField.inclusion h) = Γ'.relIndex Γ ∧ IsUnramifiedEmbedding (IntermediateField.inclusion h) ∧
  ((∀ γ ∈ Γ, ∀ δ ∈ Γ', γ * δ * γ⁻¹ ∈ Γ') → (∀ l : ℕ, (∀ γ ∈ Γ, ∃ k : ℕ, γ ^ l ^ k ∈ Γ') → IsUnramifiedGaloisLExtension₃ (IntermediateField.inclusion h) l) ∧
    ∃ P : Subgroup (X.K Γ' ≃ₐ[ℂ] X.K Γ'), Nat.card P = Γ'.relIndex Γ ∧ ∀ s ∈ P, ∃ γ ∈ Γ, ∀ a, (s a).1 = X.act γ a.1)
def G1 : Prop := ∀ (G M : Type) [Group G] [TopologicalSpace G] [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) (S : ShimuraDatum G), S.Ok → ∀ ν h, S.Bd X ν → S.IsCMPoint h → ∃ Q : Subgroup (AbsoluteGaloisGroupRationals × G), (∀ q, q ∈ Q ↔ S.G0 X ν h q.1 q.2) ∧ IsClosed (Q : Set (AbsoluteGaloisGroupRationals × G)) ∧ ∀ s ∈ S.PointStabilizerSet h, (1, s) ∈ Q
def G2 : Prop := ∀ (G M : Type) [Group G] [TopologicalSpace G] [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) (S : ShimuraDatum G), S.Ok → ∀ ν h σ r, S.Bd X ν → S.IsCMPoint h → (∀ n : ℕ, n ≠ 0 →
  (σ, r) ∈ closure {q : AbsoluteGaloisGroupRationals × G | q.1 ∈ S.W h ∧ ∃ p u, IsFrobeniusAtValuation₂ p u q.1 ∧ ¬ p ∣ n ∧ ∃ s ∈ S.PointStabilizerSet h, q.2 = s * S.pi h u}) → S.G0 X ν h σ r
def F1 : Prop := ∀ (G M : Type) [Group G] [TopologicalSpace G] [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) (S : ShimuraDatum G), S.Ok → ∀ ν h σ r (s : ℂ ≃+* ℂ) N y, S.Bd X ν → S.IsCMPoint h → S.G0 X ν h σ r → (∀ c : Qb, s c = σ c) → ∃ f : X.K (S.ComponentFuchsianGroup N y) →+* X.K (S.ComponentFuchsianGroup N (r * y)),
  ∀ a x z z', S.LevelEquivalent N z y h x → S.LevelEquivalent N z' (r * y) h (r * x) → (∀ c, X.HasMeromorphicValueAt a.1 z c → X.HasMeromorphicValueAt (f a).1 z' (s c)) ∧ ∀ n, ν N ≤ n → S.HasBoundedPoleAtOrbit X N n y z a.1 → S.HasBoundedPoleAtOrbit X N n (r * y) z' (f a).1
def F2 : Prop := ∀ (G M : Type) [Group G] [TopologicalSpace G] [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) (S : ShimuraDatum G), S.Ok → ∀ ν h σ r (s : ℂ ≃+* ℂ) R, S.Tr X R → S.Bd X ν → S.IsCMPoint h → S.G0 X ν h σ r → (∀ c : Qb, s c = σ c) → ∃ f, IsSemilinearEquivariantAut R s f ∧
  ∀ φ y, (∀ c, X.HasMeromorphicValueAt (φ.1 y) h c → X.HasMeromorphicValueAt ((f φ).1 (r * y)) h (s c)) ∧ (φ.1 y = 0 → (f φ).1 (r * y) = 0) ∧
    ∀ N n, S.IsEquivariantOfLevel X N φ.1 → ν N ≤ n → S.HasBoundedPoleAtOrbit X N n y h (φ.1 y) → S.HasBoundedPoleAtOrbit X N n (r * y) h ((f φ).1 (r * y))
def G3 : Prop := ∀ (G M : Type) [Group G] [TopologicalSpace G] [Field M] [Algebra ℂ M] (X : MeromorphicFunctionField₂ M) (S : ShimuraDatum G), S.Ok → ∀ ν h, S.Bd X ν → S.IsCMPoint h → ∃ r, IsReciprocityMap S h r ∧ ∀ σ ∈ S.W h, S.G0 X ν h σ (r σ)
def AlgebraicClosureTransfer₂ : Prop := ∀ l, AuxiliaryPrimeCharacterProperty (HE.Cl ℚ) l → AuxiliaryPrimeCharacterProperty Qb l
end PadicSections.G.ShimuraCanonicalModel

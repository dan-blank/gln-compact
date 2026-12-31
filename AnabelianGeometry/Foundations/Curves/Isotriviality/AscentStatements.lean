import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models
import AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.GenusAscent
import AnabelianGeometry.Foundations.Curves.Isotriviality.Generators
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.B

def IsotrivialFrobeniusWithGenerators : Prop :=
  ∀ (p : ℕ) (k E : Type) [Field k] [Field E] [Algebra k E] [CharP k p], p.Prime → IsAlgClosed k →
    IsFunField k E → ¬ IsNonIsotrivial k E → ∃ (J : Finset E) (s : ConstantPreservingAut₃ k E) (N : ℕ),
      Subfield.closure (Set.range (algebraMap k E) ∪ (J : Set E)) = ⊤ ∧ 1 ≤ N ∧
      (∀ c : k, s.σ (algebraMap k E c) = algebraMap k E (c ^ p ^ N)) ∧ ∀ y ∈ J, s.σ y = y

def IsotrivialOfFrobeniusAutomorphism : Prop :=
  ∀ (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] [CharP k p], p.Prime →
    IsFunField k F → ∀ (J : Finset F) (τ : RingAut F) (N : ℕ),
      Subfield.closure (Set.range (algebraMap k F) ∪ (J : Set F)) = ⊤ → 1 ≤ N →
      (∀ c : k, τ (algebraMap k F c) = algebraMap k F (c ^ p ^ N)) → (∀ y ∈ J, τ y = y) →
      ¬ IsNonIsotrivial k F

def AutomorphismPowerCommutes : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra k E], Finite (E ≃ₐ[k] E) → ∀ σ : RingAut E,
    (∀ c : k, ∃ c' : k, σ (algebraMap k E c) = algebraMap k E c') →
    (∀ c : k, ∃ c' : k, σ.symm (algebraMap k E c) = algebraMap k E c') →
    ∃ m : ℕ, 1 ≤ m ∧ ∀ (γ : E ≃ₐ[k] E) (z : E), (σ ^ m) (γ z) = γ ((σ ^ m) z)

def CommutingGaloisDescent : Prop :=
  ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] [IsGalois F E], IsAlgClosed k → IsFunField k F → IsFunField k E →
    ∀ (J : Finset E) (σ : RingAut E) (Q : ℕ), 0 < Q →
      Subfield.closure (Set.range (algebraMap k E) ∪ (J : Set E)) = ⊤ →
      (∀ c : k, σ (algebraMap k E c) = algebraMap k E (c ^ Q)) → (∀ y ∈ J, σ y = y) →
      (∀ (γ : E ≃ₐ[F] E) (z : E), σ (γ z) = γ (σ z)) →
      ∃ (J' : Finset F) (τ : RingAut F),
        Subfield.closure (Set.range (algebraMap k F) ∪ (J' : Set F)) = ⊤ ∧
        (∀ c : k, τ (algebraMap k F c) = algebraMap k F (c ^ Q)) ∧ ∀ y ∈ J', τ y = y

end PadicSections.G.Mv

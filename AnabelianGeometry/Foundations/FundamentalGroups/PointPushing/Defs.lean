import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Statement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def AutExtendsToAlgClosure : Prop :=
  ∀ (K A : Type) [Field K] [Field A] [Algebra K A], IsAlgClosed A → Algebra.IsAlgebraic K A →
    ∀ ψ : K ≃+* K, ∃ si : A ≃+* A, ∀ y : K, si (algebraMap K A y) = algebraMap K A (ψ y)

def InvariantValuationExtension : Prop :=
  ∀ (K A : Type) [Field K] [Field A] [Algebra K A], IsAlgClosed A → Algebra.IsAlgebraic K A →
    ∀ (V : ValuationSubring K) (ψ : K ≃+* K), (∀ a, ψ a ∈ V ↔ a ∈ V) →
    ∃ O : ValuationSubring A, O.comap (algebraMap K A) = V ∧
      ∃ si : A ≃+* A, (∀ y : K, si (algebraMap K A y) = algebraMap K A (ψ y)) ∧
        ∀ b, si b ∈ O ↔ b ∈ O

end G
end PadicSections

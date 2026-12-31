import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Statement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def AutExtendsToAlgClosure : Prop :=
  ∀ (K A : Type) [Field K] [Field A] [Algebra K A], IsAlgClosed A → Algebra.IsAlgebraic K A →
    ∀ ψ : K ≃+* K, ∃ si : A ≃+* A, ∀ y : K, si (algebraMap K A y) = algebraMap K A (ψ y)

end G
end PadicSections

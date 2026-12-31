import Mathlib
import AnabelianGeometry.Foundations.Valuations.GaussValuation.ReductionDefs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Polynomial

def TraceMatrixInvertible : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (z : L),
    GrdSet (k₁ := k₁) p z → ∀ [Module.Finite (IntermediateField.adjoin k₁ {z}) L],
    ∀ (d : ℕ) (e : Fin d → L),
      (∀ x ∈ adjoinIntegralClosure (k₁ := k₁) z, ∃ P : Fin d → Polynomial k₁, x = ∑ j, Polynomial.aeval z (P j) * e j) →
      (∀ P : Fin d → Polynomial k₁, ∑ j, Polynomial.aeval z (P j) * e j = 0 → ∀ j, P j = 0) →
      (∀ j, e j ∈ adjoinIntegralClosure (k₁ := k₁) z) →
      (Matrix.of fun j k => Algebra.trace (IntermediateField.adjoin k₁ {z}) L (e j * e k)).det ≠ 0

end G
end PadicSections

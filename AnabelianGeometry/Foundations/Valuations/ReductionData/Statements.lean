import Mathlib
import AnabelianGeometry.Foundations.Valuations.GaussValuation.ReductionDefs

noncomputable section

namespace PadicSections
namespace G

def GaussFundamentalInequality : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z →
    ∀ (ι : Type) [Fintype ι] (W : ι → ValuationSubring L), Function.Injective W →
      (∀ i, GrdGauss O z (W i)) → ∀ (m : ι → ℕ) (x : ∀ i, Fin (m i) → L), (∀ i j, x i j ∈ W i) →
      (∀ i (P : Fin (m i) → Polynomial k₁), (∀ j n, (P j).coeff n ∈ O) →
        (W i).valuation (∑ j, Polynomial.aeval z (P j) * x i j) < 1 →
        ∀ j n, O.valuation ((P j).coeff n) < 1) →
      ∑ i, m i ≤ Module.finrank (IntermediateField.adjoin k₁ {z}) L

end G
end PadicSections

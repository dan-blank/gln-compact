import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

namespace PadicSections
namespace G
open B

def AdditiveGroupProposition : Prop :=
  ∀ (k W : Type) [Field k] [IsAlgClosed k] (p s : ℕ) [CharP k p], p.Prime → 1 ≤ s →
    ∀ [AddCommGroup W] [Module k W] [FiniteDimensional k W] [Nontrivial W] (T : W ≃+ W),
      (∀ (c : k) (v : W), T (c • v) = c ^ (p ^ s) • T v) → ∃ v : W, v ≠ 0 ∧ T v = v

end G
end PadicSections

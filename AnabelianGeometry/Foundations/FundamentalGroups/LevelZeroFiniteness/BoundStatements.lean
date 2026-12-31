import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic

noncomputable section

namespace PadicSections
namespace G
namespace FrattiniQuotientBounds

open B FrattiniFrame

def BdHyp (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (p g l t : ℕ)
    (T : Set (HPlace k L)) : Prop :=
  IsAlgClosed k ∧ CharP k p ∧ p.Prime ∧ PadicSections.V.IsAlgebraicOverFiniteField k ∧ l.Prime ∧ (l : k) ≠ 0 ∧
    IsFunField k L ∧ IsGenus k L (g : ℤ) ∧ IsAlgClosed A ∧ Algebra.IsAlgebraic L A ∧
    T.Finite ∧ T.ncard ≤ t

end FrattiniQuotientBounds
end G
end PadicSections

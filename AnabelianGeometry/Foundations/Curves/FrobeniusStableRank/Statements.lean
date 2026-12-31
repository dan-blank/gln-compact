import Mathlib
import AnabelianGeometry.Foundations.Curves.DualCohomology.Defs
import AnabelianGeometry.Foundations.LinearAlgebra.SemilinearStableRank.Statements
import AnabelianGeometry.Foundations.Curves.PoleOrders.Statements

namespace PadicSections
namespace G

open PadicSections.B
open Classical

def IsFrobeniusPowerOperator {k L : Type} [Field k] [Field L] [Algebra k L] (C : Set (HPlace k L)) (D : HDiv k L)
    (q : ℕ) (H : L) (T : DualCohomologyQuotient k C D →+ DualCohomologyQuotient k C D) : Prop :=
  ∀ x : L, T (Submodule.Quotient.mk x) = Submodule.Quotient.mk (H * x ^ q)

def IsOperatorStableRank {k L : Type} [Field k] [Field L] [Algebra k L] (C : Set (HPlace k L)) (D : HDiv k L)
    (q : ℕ) (H : L) (r : ℕ) : Prop :=
  ∃ T : DualCohomologyQuotient k C D →+ DualCohomologyQuotient k C D, IsFrobeniusPowerOperator C D q H T ∧ stableRank k T = r

def IsStableRankSetting (k L : Type) [Field k] [Field L] [Algebra k L] (p al : ℕ) (C : Set (HPlace k L)) : Prop :=
  IsAlgClosed k ∧ p.Prime ∧ CharP k p ∧ 1 ≤ al ∧ IsFunField k L ∧ C.Finite ∧ C.Nonempty

def StableRankAddPlace : Prop := ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (p al : ℕ) (C : Set (HPlace k L)),
  IsStableRankSetting k L p al C → ∀ (D : HDiv k L) (H : L), 0 < D.deg → H ∈ LSp ((p ^ al - 1 : ℤ) • D) →
  (∃ T : DualCohomologyQuotient k C D →+ DualCohomologyQuotient k C D, IsFrobeniusPowerOperator C D (p ^ al) H T) ∧
  ∀ (x : HPlace k L) (r r' : ℕ), IsOperatorStableRank C D (p ^ al) H r → IsOperatorStableRank C (D + Finsupp.single x 1) (p ^ al) H r' →
    r' = r + (if HasPoleOrderAt x H ((p ^ al - 1 : ℤ) * D x) then 1 else 0)

end G
end PadicSections

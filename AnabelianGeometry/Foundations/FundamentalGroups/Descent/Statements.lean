import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.AbstractFrame

noncomputable section

namespace PadicSections
namespace G
namespace LevelPointProjections

open B FrattiniFrame LabelledGroupData

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

def FramedObjectHypotheses (l m b : ℕ) {n s : ℕ} {Q : Type} [Group Q] (S : Fin n → HPlace k L)
    (nuS : towerGaloisGroup₂ k L A l (Set.range S) →* Q) (ze : k) (P : Fin s → HPlace k L) : Prop :=
  IsAlgClosed k ∧ IsFunField k L ∧ IsAlgClosed A ∧ Algebra.IsAlgebraic L A ∧ l.Prime ∧
    (l : k) ≠ 0 ∧ Function.Injective S ∧ Function.Injective P ∧ (∀ a c, P a ≠ S c) ∧
    Function.Surjective nuS ∧ nuS.ker = frattiniSeries₂ (towerGaloisGroup₂ k L A l (Set.range S)) l m ∧
    IsPrimitiveRoot ze (l ^ b)

end LevelPointProjections
end G
end PadicSections

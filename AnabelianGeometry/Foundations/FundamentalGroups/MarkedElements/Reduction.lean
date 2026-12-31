import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Statement
import AnabelianGeometry.Foundations.ProfiniteGroups.FibreProductActions.MatchedActionsStatement

noncomputable section

namespace PadicSections
namespace G
namespace TypeZeroMarkedElements

open B
open Pointwise

def MarksAreInertia (l : ℕ) {k : Type} [Field k] {n : ℕ} (a : Fin n → Option k) (x : Fin n → HR.MarkedLineGaloisGroup l a) : Prop :=
  ∀ i, ∃ W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (HR.ptS a),
    twOverSet k (RatFunc k) {V | HR.OverPt (a i) V} _ W.1 ∧
    ∃ f : HR.MarkedLineGaloisGroup l a, twStab W = MulAut.conj f • (Subgroup.zpowers (x i)).topologicalClosure

def HypothesesTransportAlongIso : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (D D' : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [Group D'] [TopologicalSpace D'] [IsTopologicalGroup D'] {I : Type} [DecidableEq I]
    (x : I → D) (ch : I → D →* Multiplicative ℤ_[l]) (e : D ≃ₜ* D'),
    GenusZeroNumberField.IsMarkedProLGroup l D x ch →
    GenusZeroNumberField.IsMarkedProLGroup l D' (fun i => e (x i)) (fun i => (ch i).comp e.symm.toMulEquiv.toMonoidHom)

end TypeZeroMarkedElements
end G
end PadicSections

import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.SuccessorLevel

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace NextLevelUnipotent
open B FrattiniFrame MultiplicityOne₂ KernelFrattiniClosed

namespace FrattiniQuotientAction
variable {l n : ℕ} [Fact l.Prime] {I : Type} {C : I → Cv l} {Qm G : Type} [Group Qm] [Group G]
  [TopologicalSpace G] {V : FramedCuspidalLevel C n Qm G} {X : VirtualCurveGroupData l} {e0 : X.DD}
variable (J : NextLevelData.In V X e0)

instance cK : CompactSpace J.π₁.ker := J.groupEquivNextLevelKernel.toHomeomorph.compactSpace

end FrattiniQuotientAction
end NextLevelUnipotent
end G
end PadicSections

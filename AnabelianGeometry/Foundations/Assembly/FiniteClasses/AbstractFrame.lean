import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData

namespace PadicSections
namespace G
namespace FrameLevelRelation

open LabelledGroupData

structure Frame where
  O : Type
  sz : O → ℕ
  Ext : O → O → Prop
  Q : Type
  [grpQ : Group Q]
  dat : ℕ → O → Dat Q
  IsoL : (ℕ → O) → (ℕ → O) → Prop
  U : Ultrafilter ℕ
  m : ℕ

attribute [instance] Frame.grpQ

variable (F : Frame)

end FrameLevelRelation
end G
end PadicSections

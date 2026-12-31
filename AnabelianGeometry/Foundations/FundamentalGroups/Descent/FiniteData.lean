import Mathlib

namespace PadicSections
namespace G
namespace LabelledGroupData

structure Dat (Q : Type) [Group Q] where
  Gp : Type
  [grp : Group Gp]
  stab : ℕ → Set (Subgroup Gp)
  nu : Gp →* Q
  can : ℕ → Set Gp
  rk : Subgroup Gp → ℕ

attribute [instance] Dat.grp

variable {Q : Type} [Group Q]

end LabelledGroupData
end G
end PadicSections

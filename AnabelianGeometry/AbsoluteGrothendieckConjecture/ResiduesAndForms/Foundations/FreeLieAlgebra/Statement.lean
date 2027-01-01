import Mathlib

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Lie

inductive Gen (m g : ℕ) : Type
  | xi : Fin m → Gen m g
  | w : Fin g → Gen m g
  | u : Fin g → Gen m g
  deriving DecidableEq

end AbsoluteGrothendieck.ResiduesAndForms.C.Lie

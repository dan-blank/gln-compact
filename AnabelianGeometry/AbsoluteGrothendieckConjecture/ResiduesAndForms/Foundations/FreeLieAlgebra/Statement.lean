import Mathlib

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Lie

inductive Gen (m g : ℕ) : Type
  | xi : Fin m → Gen m g
  | w : Fin g → Gen m g
  | u : Fin g → Gen m g
  deriving DecidableEq

abbrev FreeAlgebraOnGenerators (K : Type*) [Field K] (m g : ℕ) := FreeAlgebra K (Gen m g)

variable {K : Type*} [Field K] {m g : ℕ}

noncomputable def coeff (x : FreeAlgebraOnGenerators K m g) (v : List (Gen m g)) : K :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid x).coeff (FreeMonoid.ofList v)

end AbsoluteGrothendieck.ResiduesAndForms.C.Lie

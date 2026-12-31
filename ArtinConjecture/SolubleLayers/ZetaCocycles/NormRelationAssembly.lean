import ArtinConjecture.SolubleLayers.ZetaCocycles.FittingAssembly
import ArtinConjecture.SolubleLayers.TwistPolynomials.Fields

noncomputable section

namespace ArtinSoluble.Z

open Iwasawa

attribute [local instance] instFintypeQuot

variable {p : ℕ} [Fact p.Prime] {B : Base p} {D : R.Setting p} {L L₁ : LimitField p} {S S' : Set (Place p)} {X : R.Slice D}

theorem reached_of_G (h : G.Reached D L) : Reached D L := by
  induction h with
  | K => exact reached_K D
  | Kω => exact reached_Kω D
  | step _ a b c ih => exact ih.step a b c

end ArtinSoluble.Z

import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.InducedFiniteLevel

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
open FiniteLengthSystem PP Tower Tower.Sight
namespace Gr
variable {A : Arith} {dg : Degree A} {R : Reg}

variable {S : R.tower.Sight}
instance (j) : Nonempty (S.P j) := card_pos_iff.1 (Nat.cast_pos.1 (S.card_pos j))
abbrev InducedPlaceFamilyLattice (A : Arith) (S : R.tower.Sight) := MeanLengthFamily S.P (T0 A R)
def DF (A : Arith) (S : R.tower.Sight) (j : ℕ) : Sublattice (InducedPlaceFamilyLattice A S j) where
  carrier := {x | ∀ p u, A.Word (x p u)}
  supClosed' x a y b p u := Arith.word_sup (S := x p u) (S' := y p u) (a p u) (b p u)
  infClosed' x a y b p u := Arith.word_inf (S := x p u) (S' := y p u) (a p u) (b p u)
end Gr
end HeightLimitLattices

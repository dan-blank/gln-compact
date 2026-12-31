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
def eF (j : ℕ) (x : InducedPlaceFamilyLattice A S j) : A.M.Sub ((R.G j × R.σ j) × (S.P j × Bool)) := fam fun p => ioS (R.π j) (x p ())
def eH (A : Arith) (S : R.tower.Sight) (j : ℕ) : LatticeHom (InducedPlaceFamilyLattice A S j) (A.M.Sub ((R.G j × R.σ j) × (S.P j × Bool))) where
  toFun := eF j
  map_sup' x y := (congrArg Sub.pi (funext fun p : S.P j × Bool => inducedSub_sup (π := R.π j) (x p.1 ()) (y p.1 ()))).trans
    (Sub.pi_sup _ _)
  map_inf' x y := (congrArg Sub.pi (funext fun p : S.P j × Bool => inducedSub_inf (π := R.π j) (x p.1 ()) (y p.1 ()))).trans
    (Sub.pi_inf _ _)
def DF (A : Arith) (S : R.tower.Sight) (j : ℕ) : Sublattice (InducedPlaceFamilyLattice A S j) where
  carrier := {x | ∀ p u, A.Word (x p u)}
  supClosed' x a y b p u := Arith.word_sup (S := x p u) (S' := y p u) (a p u) (b p u)
  infClosed' x a y b p u := Arith.word_inf (S := x p u) (S' := y p u) (a p u) (b p u)
theorem word_familySubobject {j} {x : InducedPlaceFamilyLattice A S j} (h : x ∈ DF A S j) : A.Word (eF j x) :=
  Arith.word_pi (S := fun p : S.P j × Bool => ioS (R.π j) (x p.1 ())) fun p => word_inducedSub (h p.1 ())
theorem w_eq (j) : S.s.w j = card (R.G j) * card (R.σ j) * (card (S.P j) * 2) := by
  rw [S.w_eq]
  change ((card ((R.G j × R.σ j) × (S.P j × Bool)) : ℕ) : ℝ) = _
  simp only [card_prod, card_bool]
  push_cast; rfl
theorem length_familySubobject_eq_mul_val (j) (x : InducedPlaceFamilyLattice A S j) : lg (eF j x) = S.s.w j * val x := by
  have a := (S.card_pos j).ne'
  have b : (card (R.σ j) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
  rw [eF, fam, length_pi₂, FamT.val_def, w_eq]
  simp only [length_inducedSub, Fintype.sum_prod_type, val_eq_inv_card_mul_length, weightAux, Finset.sum_const, Finset.card_univ, card_bool,
    nsmul_eq_mul, ← Finset.mul_sum]
  push_cast
  field_simp
end Gr
end HeightLimitLattices

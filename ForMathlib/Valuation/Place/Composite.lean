import ForMathlib.Valuation.Extension.Basic
import ForMathlib.Valuation.Place.Specialization

open IsLocalRing

noncomputable section

namespace ValuationSubring

open FunctionField

variable {K : Type*} [Field K] (V : ValuationSubring K)

theorem residue_eq_zero_iff_valuation_lt_one (a : V) : residue V a = 0 ↔ V.valuation a < 1 :=
  (residue_eq_zero_iff a).trans (V.valuation_lt_one_iff a)

def place : PlaceOver ℤ K (ResidueField V) where
  ring := V
  hom := residue V
  hom_eq_zero := V.residue_eq_zero_iff_valuation_lt_one
  algebraMap_mem := by simp
  hom_algebraMap n := (map_intCast (residue V) n).trans (eq_intCast _ n).symm

def reduce (f : K) : ResidueField V := V.place.toSpecialization f

@[simp] theorem reduce_coe (a : V) : V.reduce a = residue V a := dif_pos a.2

variable (U : ValuationSubring (ResidueField V)) {f : K}

end ValuationSubring

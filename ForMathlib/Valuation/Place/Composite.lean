import ForMathlib.Valuation.Extension.Basic
import ForMathlib.Valuation.Place.Specialization

open IsLocalRing

namespace FunctionField.PlaceOver

variable {k K S L : Type*} [CommRing k] [Field K] [Field S] [Field L] [Algebra k K] [Algebra k S]
  [Algebra S L]

def composite (φ : PlaceOver k K S) (w : ValuationSubring L) : ValuationSubring K where
  carrier := {a | a ∈ φ.ring ∧ algebraMap S L (φ.toSpecialization a) ∈ w}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' ha hb :=
    ⟨add_mem ha.1 hb.1, by simpa [φ.toSpecialization.map_add ha.1 hb.1] using add_mem ha.2 hb.2⟩
  mul_mem' ha hb :=
    ⟨mul_mem ha.1 hb.1, by simpa [φ.toSpecialization.map_mul ha.1 hb.1] using mul_mem ha.2 hb.2⟩
  neg_mem' ha := ⟨neg_mem ha.1, by simpa [φ.toSpecialization.map_neg ha.1] using ha.2⟩
  mem_or_inv_mem' a := by
    wlog ha : a ∈ φ.ring generalizing a
    · simpa only [inv_inv] using (this a⁻¹ ((φ.ring.mem_or_inv_mem a).resolve_left ha)).symm
    obtain zero | ne := eq_or_ne (φ.toSpecialization a) 0
    · exact .inl ⟨ha, by simp [zero]⟩
    simpa [ha, φ.inv_mem ne, φ.toSpecialization.map_inv ha (φ.inv_mem ne)] using w.mem_or_inv_mem _

variable {φ : PlaceOver k K S} {w : ValuationSubring L} {a : K}

end FunctionField.PlaceOver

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

def composite : ValuationSubring K := V.place.composite U

end ValuationSubring

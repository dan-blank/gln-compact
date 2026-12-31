import Mathlib

noncomputable section

namespace PadicSections.G
namespace GenBCStepAutA

open scoped TensorProduct

def TwistedAlgebraAlong {ka : Type} [Field ka] (C : Type) [CommRing C] (_f : ka →+* C) : Type := C

instance instCommRingTw {ka : Type} [Field ka] (C : Type) [CommRing C] (f : ka →+* C) :
    CommRing (TwistedAlgebraAlong C f) := ‹CommRing C›

instance instAlgebraTw {ka : Type} [Field ka] (C : Type) [CommRing C] (f : ka →+* C) :
    Algebra ka (TwistedAlgebraAlong C f) := f.toAlgebra

theorem uniq {A' L' Lb : Type} [Field A'] [Field L'] [Field Lb] [Algebra A' L'] (jL : Lb →+* L')
    (htop : IntermediateField.adjoin A' (Set.range jL) = ⊤) (f g : L' →+* L')
    (hA : ∀ a, f (algebraMap A' L' a) = g (algebraMap A' L' a)) (hj : ∀ x, f (jL x) = g (jL x)) :
    f = g := by
  let E : IntermediateField A' L' :=
    { carrier := (RingHom.eqLocusField f g : Set L')
      mul_mem' := fun hx hy => (RingHom.eqLocusField f g).mul_mem hx hy
      one_mem' := (RingHom.eqLocusField f g).one_mem
      add_mem' := fun hx hy => (RingHom.eqLocusField f g).add_mem hx hy
      zero_mem' := (RingHom.eqLocusField f g).zero_mem
      algebraMap_mem' := hA
      inv_mem' := fun _ hx => (RingHom.eqLocusField f g).inv_mem hx }
  have hle : IntermediateField.adjoin A' (Set.range jL) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨x, rfl⟩; exact hj x
  ext y
  have : y ∈ E := hle (htop ▸ IntermediateField.mem_top)
  exact this

end GenBCStepAutA
end PadicSections.G

import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace ReducedAutomorphismAction

variable {T T' : Type} [Field T] [Field T'] (W : ValuationSubring T)

def ghW (gh : T ≃+* T) (hW : W.comap gh.toRingHom = W) : W ≃+* W where
  toFun a := ⟨gh a, by
    have h : (a : T) ∈ W.comap gh.toRingHom := by rw [hW]; exact a.2
    exact h⟩
  invFun a := ⟨gh.symm a, by
    have h : gh.symm (a : T) ∈ W.comap gh.toRingHom ↔ gh.symm (a : T) ∈ W := by rw [hW]
    apply h.mp
    show gh (gh.symm (a : T)) ∈ W
    rw [RingEquiv.apply_symm_apply]; exact a.2⟩
  left_inv a := Subtype.ext (gh.symm_apply_apply _)
  right_inv a := Subtype.ext (gh.apply_symm_apply _)
  map_mul' a b := Subtype.ext (map_mul gh _ _)
  map_add' a b := Subtype.ext (map_add gh _ _)

@[simp] theorem ghW_val (gh : T ≃+* T) (hW : W.comap gh.toRingHom = W) (a : W) :
    ((ghW W gh hW a : W) : T) = gh a := rfl

@[simp] theorem ghW_symm_val (gh : T ≃+* T) (hW : W.comap gh.toRingHom = W) (a : W) :
    (((ghW W gh hW).symm a : W) : T) = gh.symm a := rfl

variable {W} (r : W →+* T') (hr : Function.Surjective r)

end ReducedAutomorphismAction
end G
end PadicSections

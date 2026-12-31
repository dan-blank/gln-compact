import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G
namespace BaseFieldIsoTransport

open B

variable {k k' L : Type} [Field k] [Field k'] [Field L] [Algebra k L] [Algebra k' L]
  (φ : k ≃+* k') (hc : ∀ x, algebraMap k L x = algebraMap k' L (φ x))

include hc in
theorem hc' (y : k') : algebraMap k' L y = algebraMap k L (φ.symm y) := by
  rw [hc, RingEquiv.apply_symm_apply]

include hc in
theorem range_eq : Set.range (algebraMap k L) = Set.range (algebraMap k' L) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨φ x, (hc x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨φ.symm x, (hc' φ hc x).symm⟩

def hpTo (V : HPlace k' L) : HPlace k L :=
  ⟨V.1, fun c => by rw [hc]; exact V.2.1 _, V.2.2⟩

def hpOf (V : HPlace k L) : HPlace k' L :=
  ⟨V.1, fun c => by rw [hc' φ hc]; exact V.2.1 _, V.2.2⟩

def hpEquiv : HPlace k' L ≃ HPlace k L where
  toFun := hpTo φ hc
  invFun := hpOf φ hc
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem hpEquiv_val (V : HPlace k' L) : (hpEquiv φ hc V).1 = V.1 := rfl

include hc in
theorem comp_eq : (algebraMap k' L).comp φ.toRingHom = (RingHom.id L).comp (algebraMap k L) := by
  ext x
  simp [hc]

include hc in
theorem isAlgebraic_iff (a : L) : IsAlgebraic k a ↔ IsAlgebraic k' a :=
  (isAlgebraic_ringHom_iff_of_comp_eq φ (RingHom.id L) Function.injective_id (comp_eq φ hc)).symm

end BaseFieldIsoTransport
end G
end PadicSections

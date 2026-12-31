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

end BaseFieldIsoTransport
end G
end PadicSections

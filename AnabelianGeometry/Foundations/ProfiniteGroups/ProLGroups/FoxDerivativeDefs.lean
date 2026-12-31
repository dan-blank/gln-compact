import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.GroupAlgebraDifferences

noncomputable section

namespace PadicSections
namespace G
namespace FoxDerivativeDenseFamily

open MonoidAlgebra GroupAlgebraDifferences

variable {l : ℕ} {Q : Type} [Group Q] {d : ℕ}

abbrev Vec (l : ℕ) (Q : Type) [Group Q] (d : ℕ) :=
  Multiplicative (Fin d → MonoidAlgebra (ZMod l) Q)

theorem of_inv_mul (q : Q) (a : MonoidAlgebra (ZMod l) Q) :
    of (ZMod l) Q q⁻¹ * (of (ZMod l) Q q * a) = a := by
  rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

theorem of_mul_inv (q : Q) (a : MonoidAlgebra (ZMod l) Q) :
    of (ZMod l) Q q * (of (ZMod l) Q q⁻¹ * a) = a := by
  rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

def leftMulVec (q : Q) : Vec l Q d ≃* Vec l Q d where
  toFun v := Multiplicative.ofAdd (fun k => of (ZMod l) Q q * Multiplicative.toAdd v k)
  invFun v := Multiplicative.ofAdd (fun k => of (ZMod l) Q q⁻¹ * Multiplicative.toAdd v k)
  left_inv v := by
    apply Multiplicative.toAdd.injective; funext k
    simp only [toAdd_ofAdd, of_inv_mul]
  right_inv v := by
    apply Multiplicative.toAdd.injective; funext k
    simp only [toAdd_ofAdd, of_mul_inv]
  map_mul' v w := by
    apply Multiplicative.toAdd.injective; funext k
    simp only [toAdd_ofAdd, toAdd_mul, Pi.add_apply, mul_add]

def act : Q →* MulAut (Vec l Q d) where
  toFun := leftMulVec
  map_one' := by
    apply MulEquiv.ext; intro v; apply Multiplicative.toAdd.injective; funext k
    change of (ZMod l) Q 1 * Multiplicative.toAdd v k = Multiplicative.toAdd v k
    rw [map_one, one_mul]
  map_mul' p q := by
    apply MulEquiv.ext; intro v; apply Multiplicative.toAdd.injective; funext k
    change of (ZMod l) Q (p * q) * Multiplicative.toAdd v k =
      of (ZMod l) Q p * (of (ZMod l) Q q * Multiplicative.toAdd v k)
    rw [map_mul, mul_assoc]

end FoxDerivativeDenseFamily
end G
end PadicSections

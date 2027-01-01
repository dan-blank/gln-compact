import AnabelianGeometry.Foundations.Curves.GeometricFunctionField.Frobenius
import AnabelianGeometry.Foundations.Curves.DivisorFiniteness.EffectiveDivisorsAndClasses
import AnabelianGeometry.Foundations.Curves.UltraproductRiemannRoch.ValuationLemmas

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂
namespace OrderBoundMultiplication

open FunctionFieldLFunctionRoots

theorem orderGe_mul {k L : Type} [Field k] [Field L] [Algebra k L] {x : B.HPlace k L} {a b : L}
    {m n : ℤ} (ha : Og x a m) (hb : Og x b n) : Og x (a * b) (m + n) := by
  intro t ht
  have h0 : x.1.valuation t ≠ 0 := by
    rw [ne_eq, map_eq_zero]; exact uniformizer_ne_zero₅ _ t ht
  rw [map_mul, zpow_add₀ h0]
  exact mul_le_mul' (ha t ht) (hb t ht)

theorem mem_riemannRochSpace_iff_forall_order_ge {k L : Type} [Field k] [Field L] [Algebra k L] (D : B.HDiv k L) (f : L) :
    f ∈ B.LSp D ↔ ∀ x, Og x f (-(D x)) := by
  rw [mem_riemannRochSpace_iff₄]; rfl

end OrderBoundMultiplication
end FunctionFieldLFunctionRoots₂
end G
end PadicSections

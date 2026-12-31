import Mathlib

namespace PadicSections
namespace G
namespace VirtualEigenvalueFunctions₂

open Polynomial

noncomputable section

open Classical in
def ofMultisetUnits {F : Type} [Field F] (m : Multiset F) : MonoidAlgebra ℤ Fˣ :=
  (m.map fun a => if h : a = 0 then 0 else MonoidAlgebra.of ℤ Fˣ (Units.mk0 a h)).sum

end

end VirtualEigenvalueFunctions₂
end G
end PadicSections

import Mathlib
import ForMathlib.Compatibility.MemLp

namespace PadicSections
namespace G
namespace EulerProductSignedSet

open PowerSeries

noncomputable section

variable {F : Type} [Field F]

def oneSubU (a : F) : (PowerSeries F)ˣ :=
  have h : IsUnit (1 - C a * X : PowerSeries F) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  h.unit

def euler (n : F →₀ ℤ) : (PowerSeries F)ˣ := n.prod (fun a m => (oneSubU a) ^ (-m))

def psum (n : F →₀ ℤ) (m : ℕ) : F := n.sum (fun a c => (c : F) * a ^ m)

end

end EulerProductSignedSet
end G
end PadicSections

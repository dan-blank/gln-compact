import Mathlib
import ZilberPink.UniversalFamily.CoversAndMonodromy.Covers
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace HypothesesPart1.AS
open Matrix Complex Filter Topology Metric SiegelZilberPink SiegelZilberPink.AxSchanuelOnArc
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def zr {p : Type} (A : Matrix p p ℤ) : Matrix p p ℝ := A.map (Int.cast : ℤ → ℝ)

end HypothesesPart1.AS

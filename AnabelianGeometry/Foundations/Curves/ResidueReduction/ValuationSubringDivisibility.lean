import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section

open Classical

namespace PadicSections.G.FunctionReductionAdditive

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} {u : ValuationSubring C.F}
  (rd : u →+* C.F)

def Red (x y : C.F) : Prop := ∃ h : x ∈ u, rd ⟨x, h⟩ = y

variable {rd}

end PadicSections.G.FunctionReductionAdditive

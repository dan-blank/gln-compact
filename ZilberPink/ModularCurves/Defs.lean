import Mathlib
import ZilberPink.ModularCurves.Statement


namespace ZilberPinkModularCurves

open UpperHalfPlane Metric

noncomputable section

def ee (u : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * u)

def modularJComplex₂ (z : ℂ) : ℂ := modularJ (UpperHalfPlane.ofComplex z)

end

end ZilberPinkModularCurves

import Mathlib
section
open Complex Set MeasureTheory Filter Topology Asymptotics
noncomputable section
namespace DedekindConjecture
namespace fin

def gR (t : ℝ) : ℝ := if 1 < t then Int.fract t else 0
def g (t : ℝ) : ℂ := (gR t : ℂ)

def M (s : ℂ) : ℂ := mellin g (-s)

end fin
end DedekindConjecture
end
end

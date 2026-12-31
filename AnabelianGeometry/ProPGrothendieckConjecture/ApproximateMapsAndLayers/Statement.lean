import Mathlib
noncomputable section
namespace ProPGrothendieck.FieldOfNormsTowers
open Function Set Filter Topology
section
variable {k : Type} [Field k]
abbrev LaurentSeriesAut (k : Type) [Field k] : Type := LaurentSeries k ≃ₐ[k] LaurentSeries k
variable (K L : Type) [Field K] [NormedField L] [Algebra K L]
abbrev FiniteGaloisSubextension : Type := FiniteGaloisIntermediateField K L
variable {K L}
variable (K L)
variable {K L}
end
end ProPGrothendieck.FieldOfNormsTowers

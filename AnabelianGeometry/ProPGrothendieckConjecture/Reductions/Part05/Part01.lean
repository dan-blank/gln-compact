import Mathlib

noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped PadicComplex
namespace ProPGrothendieck.GrothendieckReductions.S
abbrev M2 (k : Type) := Matrix (Fin 2) (Fin 2) k
abbrev Qa := AlgebraicClosure ℚ
end ProPGrothendieck.GrothendieckReductions.S

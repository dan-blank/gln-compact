import Mathlib
import Functoriality.SmallRank.Statements.SatoTate.Defs
section
open Filter MeasureTheory Equiv Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
abbrev OneBlockDominantWeight (n : ℕ) := {l : W n // Dom (fun _ : Fin n => (0 : ℕ)) l}
end SchurFunctorLifts
end
end

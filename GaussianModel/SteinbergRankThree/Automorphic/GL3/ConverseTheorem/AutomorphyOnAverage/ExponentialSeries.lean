import Mathlib

noncomputable section
namespace AutomorphicGLn.Converse.Average
open Complex Filter Topology Finsupp Asymptotics
open scoped Nat

variable {ι : Type} (z : ι → ℂ) (m : ι →₀ ℕ)

def term : ℂ := m.prod fun n i => z n ^ i / i !

@[simp] theorem term_zero : term z 0 = 1 := prod_zero_index

end AutomorphicGLn.Converse.Average

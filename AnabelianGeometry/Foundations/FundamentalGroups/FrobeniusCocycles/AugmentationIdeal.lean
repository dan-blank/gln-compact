import Mathlib

noncomputable section

namespace PadicSections.G.Kal

open Matrix TensorProduct Polynomial Module Kronecker

def Good {k Γ N : Type} [Field k] [Group Γ] [AddCommGroup N] [Module k N] (R : Representation k Γ N) : Prop :=
  ∃ r : Γ →₀ k, (r.sum fun _ x => x) = 0 ∧ (r.sum fun γ x => x • R γ) = 1

variable {k : Type} [Field k] {n : Fin 4 → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
end PadicSections.G.Kal

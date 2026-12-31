import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.CasimirHomotopy

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Finset Matrix Asymptotics
open Capelli hiding Mat word Q
open Datum (Bd)

variable {n k : ℕ} {H : ℝ}

section

variable {A : Type*} [Ring A] [Algebra ℂ A] {L : Matrix (Fin n) (Fin n) A} {u v : Mat n}

def form (L : Fin n → Fin n → A) (u w : Fin n → ℂ) : A := ∑ a, ∑ b, (u a * w b) • L a b

end

variable (a : Datum k H)

end FormsAsCovers.Summit.Tempered.Leaf

import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.Frames
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.NaturalCoefficients

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Finset Matrix Asymptotics
open Capelli hiding Mat word Q
open Datum (Bd)

attribute [-simp] Complex.coe_smul

variable {n k : ℕ} {κ : Type} {H : ℝ} {c d e : ℤ} {σ : κ × Datum k H → ℝ} {X : κ × Datum k H → Forms (k + 2)} {u w : Datum k H → Fin (k + 2) → ℂ}
  {v v' : κ × Datum k H → ExteriorFockSpace (Idx (k + 2))}

theorem up {f : Datum k H → ℂ} {g : Datum k H → ℝ} (h : f =O[⊤] g) : (fun a : κ × Datum k H => f a.2) =O[⊤] fun a => g a.2 := h.comp_tendsto le_top

variable (σ c) in
def rough : Submodule ℂ (κ × Datum k H → Forms (k + 2)) where
  carrier := {X | ∀ d B, Deg d B → (fun a => B (X a) a.2.x ∅) =O[⊤] fun a => a.2.R ^ (c + d) * σ a}
  zero_mem' _ _ _ := (isBigO_zero ..).congr_left (by simp)
  add_mem' x y d B b := ((x d B b).add (y d B b)).congr_left (by simp)
  smul_mem' c _ x d B b := ((x d B b).const_mul_left c).congr_left (by simp)

variable (h : X ∈ rough 0 σ)
include h

end FormsAsCovers.Summit.Tempered.Leaf

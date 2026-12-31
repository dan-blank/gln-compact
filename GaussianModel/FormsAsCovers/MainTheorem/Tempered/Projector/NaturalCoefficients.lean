import GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.SmoothedCoefficients

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Finset Matrix Asymptotics

attribute [-simp] Complex.coe_smul

variable {n k : ℕ} {κ : Type} {H : ℝ} {d : ℤ}

variable {σ ρ : κ × Datum k H → ℝ} {w w' : κ × Datum k H → ExteriorFockSpace (Idx (k + 2))}

def HasWordCoefficientBounds (σ : κ × Datum k H → ℝ) (w : κ × Datum k H → ExteriorFockSpace (Idx (k + 2))) : Prop :=
  ∀ L, (fun a => word a.2.l a.2.x L (w a)) =O[⊤] fun a => (∏ q : Bool × _, a.2.ratio q.2) * (a.2.R ^ L.length * σ a)

namespace HasWordCoefficientBounds

theorem zero : HasWordCoefficientBounds σ fun _ => 0 := fun _ => (isBigO_zero ..).congr_left (by simp)

variable (h : HasWordCoefficientBounds σ w)
include h

theorem add (j : HasWordCoefficientBounds σ w') : HasWordCoefficientBounds σ fun a => w a + w' a := fun L => ((h L).add (j L)).congr_left (by simp)

theorem sub (j : HasWordCoefficientBounds σ w') : HasWordCoefficientBounds σ fun a => w a - w' a := fun L => ((h L).sub (j L)).congr_left (by simp)

theorem congr (e : ∀ a, w a = w' a) : HasWordCoefficientBounds σ w' := funext e ▸ h

theorem mono (l : σ =O[⊤] ρ) : HasWordCoefficientBounds ρ w := fun L => (h L).trans ((isBigO_refl ..).mul ((isBigO_refl ..).mul l))

end HasWordCoefficientBounds

end FormsAsCovers.Summit.Tempered.Leaf

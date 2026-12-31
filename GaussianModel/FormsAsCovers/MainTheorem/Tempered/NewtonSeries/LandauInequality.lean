import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.VanishingTail
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Series

open Infinity Newton Tail Filter Topology Set
open scoped Matrix

variable {n : ℕ} {ι : Type} {H : ℝ}

variable [Tail.Small ι] {ρ r : ι → ℝ} {W V : ι → Forms n} {a j : ℤ} {B : ι → FormOperator n}

def Low (ρ : ι → ℝ) (W : ι → Forms n) : Prop := ∀ L, Tail.Bdd fun z : Pt ι n => (ρ z.1 : ℂ)⁻¹ * word (lam z.1) z.2.1 L (W z.1 z.2.1)

theorem Low.mono (h : Low ρ W) (l : ∀ i, 0 < ρ i ∧ ρ i ≤ r i) : Low r W := fun L =>
  ((Sym.index (fun i => (ρ i / r i : ℂ)) 1 fun i => by
    rw [norm_div]; exact div_le_one_of_le₀ (by simpa using abs_le_abs_of_nonneg (l i).1.le (l i).2) (norm_nonneg _)).bdd.mul (h L)).congr fun z _ => by
      have := Complex.ofReal_ne_zero.2 (l z.1).1.ne'; field_simp

end FormsAsCovers.Summit.Tempered.Series

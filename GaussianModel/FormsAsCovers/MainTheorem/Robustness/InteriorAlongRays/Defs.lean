import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.Main
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.InteriorLengths

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.InteriorAlongRays
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology QuaternionForms Hodge Robustness.Inner Set
open Grand.Limit (Divisors IsConvex)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} (𝒰 : Ultrafilter ι) (C : ι → Inner.Cover X)

abbrev Degs := ∀ i, Deg (C i).H

structure Parts (Q r : Degs C) : Prop where
  theta (i : ι) : Dom (C i).A 0 (Q i - (C i).e)
  rest (i : ι) : Dom (C i).A 0 ((C i).q - (Q i + r i))

abbrev Close (x : ℝ) (Q ω : Degs C) : Prop := Within 𝒰 C Q (-x) x ω

variable {C} in
abbrev source (Q r ω : Degs C) (a t b : ℝ) : Degs C := fun i => t • ω i + (b • r i + a • (Q i - (C i).e))

variable {C} in
abbrev top (Q r ω : Degs C) (a t b : ℝ) (i : ι) := (C i).Γ.row (source Q r ω a t b i)

variable {C} in
abbrev bot (r ω : Degs C) (a t b : ℝ) (i : ι) := (C i).Rel.row ((t + a) • ω i + b • r i)

variable {𝒰 C} {Q r ω B B' D G : Degs C} {a b s t w x y z : ℝ}

theorem flat_smul {C : Inner.Cover X} {g} (h : Dom C.A 0 g) (t : ℝ) : Dom C.A 0 (t • g) :=
  (le_total 0 t).elim (fun p => (h.smul p).congr) fun p => (h.neg.smul (neg_nonneg.2 p)).congr

theorem flat_nef {C : Inner.Cover X} {g} (h : Dom C.A 0 g) (t : ℝ) : t • g ∈ C.A.nef := by simpa using (flat_smul h t).1

namespace Parts
variable (h : Parts C Q r)
include h

theorem nef (i) : r i ∈ (C i).A.nef := by convert add_mem (add_mem (C i).e_le (flat_nef (h.theta i) (-1))) (flat_nef (h.rest i) (-1)) using 1; module

end Parts

variable (X)

end FormsAsCovers.Summit.Robustness.InteriorAlongRays

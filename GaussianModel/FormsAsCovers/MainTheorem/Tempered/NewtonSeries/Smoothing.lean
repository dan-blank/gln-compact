import GaussianModel.FormsAsCovers.MainTheorem.Tempered.NewtonSeries.LandauInequality
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Defs

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Series

open Infinity Newton Tail Asymptotics
open True.ResonantSeries (DecaysGeometrically ratio)

variable {k q d K : ℕ} {κ : Type} {X Y : ℝ → κ → Forms (k + 2)} {s δ ε u : ℝ} {c : ℤ}

def DecaysWithDerivatives (q : ℕ) (s δ : ℝ) (d : ℕ) (X : ℝ → κ → Forms (k + 2)) : Prop := ∀ D : List _, D.length ≤ q → ∀ L H,
  (fun a : κ × Datum k H => word a.2.l a.2.x L (naturalDerivativeProd a.2.l D (X a.2.R a.1) a.2.x)) =O[⊤] fun a => a.2.R ^ (-s) / a.2.l ^ (d + δ)

theorem DecaysWithDerivatives.add (a : DecaysWithDerivatives q s δ d X) (b : DecaysWithDerivatives q s δ d Y) : DecaysWithDerivatives q s δ d fun R i => X R i + Y R i :=
  fun D d L H => ((a D d L H).add (b D d L H)).congr_left (by simp)

theorem DecaysWithDerivatives.neg (a : DecaysWithDerivatives q s δ d X) : DecaysWithDerivatives q s δ d fun R i => -X R i := fun D d L H => (a D d L H).neg_left.congr_left (by simp)

theorem DecaysWithDerivatives.congr (a : DecaysWithDerivatives q s δ d X) (e : ∀ R > 0, ∀ i, X R i = Y R i) : DecaysWithDerivatives q s δ d Y := fun D d L H => (a D d L H).congr_left fun a => by rw [e _ a.2.R_pos]

theorem DecaysWithDerivatives.sub (a : DecaysWithDerivatives q s δ d X) (b : DecaysWithDerivatives q s δ d Y) : DecaysWithDerivatives q s δ d fun R i => X R i - Y R i := (a.add b.neg).congr fun _ _ _ => (sub_eq_add_neg ..).symm

end FormsAsCovers.Summit.Tempered.Series

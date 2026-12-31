import GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.Currents.TropicalClasses
import GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.LogarithmicGap

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function
open Bundles (rpow_logb ell_rpow_strictMono)
open scoped NNReal

namespace Germ

variable [Datum] {ι : Type} [Fintype ι] {o : Germ ι} {E E₁ E₂ F₁ F₂ : Lines ι} {ρ τ ρ' τ' : (ι → Hs) → ℝ≥0} {c d c' d' : o.R} {f f' : (ι → Hs) → Cl}

def Unit (o : Germ ι) (c : o.R) (A : (ι → Hs) → Prop) : Prop := ∃ E E' ρ τ a b f, o.Has E ρ a ∧ o.Has E' τ b ∧ c = a - b ∧ IsFn ⊥ f ∧
  (E' = 0 ∨ f = 1 ∧ Under E' E) ∧ ∀ z ∈ o.v.star, ‖(f z : Cl)‖₊ * τ z ≤ ρ z ∧ (A z → ρ z ≤ ‖f z‖₊ * τ z)

theorem Has.unit (h : o.Has E ρ c) (k : o.Has 0 τ d) (fn : IsFn ⊥ f) {A} (e : ∀ z, ‖f z‖₊ * τ z ≤ ρ z ∧ (A z → ρ z ≤ ‖f z‖₊ * τ z)) : o.Unit (c - d) A :=
  ⟨_, _, _, _, _, _, f, h, k, rfl, fn, .inl rfl, fun z _ => e z⟩

end Germ

end SteinbergRankThree.Picard.Minors

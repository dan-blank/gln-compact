import GaussianModel.FormsAsCovers.Correspondence.GraphAverage

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Close Filter Topology MeasureTheory
open GaussianFoundations.Ideles (Place pnorm DegOne)

variable {F : Type} [Field F] [NumberField F] {b : Place F → ℝ}

def Avoids (S : Finset (Place F)) (δ x : ℝ) : Prop := ∀ 𝔭 ∈ S, ∀ j : ℕ, δ < |x - j * Real.log (pnorm 𝔭)|

noncomputable def meanAt (b : Place F → ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := ∑' v : DegOne F, Close.weight v * b v * φ (Real.log (pnorm v.1) - x)

theorem window_real (φ : ℝ → ℝ) (x) : window (fun v : DegOne F => b v) (φ ·) x = meanAt b φ x := by
  simp [window, meanAt, Complex.ofReal_tsum]

theorem half_lt_log (𝔭 : Place F) : 1 / 2 < Real.log (pnorm 𝔭) :=
  lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭))

end FormsAsCovers.Summit.Near

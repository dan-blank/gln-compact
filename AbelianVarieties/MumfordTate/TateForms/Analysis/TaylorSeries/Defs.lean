import AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.Defs

open Complex

namespace MumfordTateTateForms
variable {σ : Type} [Fintype σ] [DecidableEq σ]

noncomputable def partialDerivAt (k : σ) (F : (σ → ℂ) → ℂ) (z : σ → ℂ) : ℂ := fderiv ℂ F z (Pi.single k 1)
noncomputable def tc (F : (σ → ℂ) → ℂ) : MvPowerSeries σ ℂ :=
  fun d => (d.toMultiset.toList.foldr partialDerivAt F) 0 / ∏ k, ((d k).factorial : ℂ)
end MumfordTateTateForms

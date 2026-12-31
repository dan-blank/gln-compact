import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.Main
import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Modules
import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.PresentedSheaves

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Laurent Filter Grand Grand.Variety FormsAsCovers.Blur.True Diagonal
open QuaternionForms hiding red ulim
open scoped ENNReal NNReal
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} (Q : HodgeSquare M)

variable (M) in
abbrev Layer.shift (g : 𝔾) : M.X.Lim →ₒ M.X.Lim := UltraPower.map late (M.acts.hom g)

variable [NeZero (2 * frank n - 2)] {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n) {𝔎 ℒ Λ : Type} [Group 𝔎] [Preorder ℒ] [OrderBot ℒ] [Ring Λ]
  (𝓒 : Cells n 𝔎 ℒ) (β : Set (GL (Fin n) 𝔸))

end FormsAsCovers.Blur.ModuleRanks

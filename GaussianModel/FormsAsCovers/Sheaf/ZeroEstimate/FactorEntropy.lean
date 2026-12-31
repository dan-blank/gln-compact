import GaussianModel.FormsAsCovers.Sheaf.ZeroEstimate.EntropyIncrement

noncomputable section

namespace FormsAsCovers.Sheaf.Zero
open GaussianFoundations.Laurent QuaternionForms Grand.Variety Finset MulOpposite
open scoped Pointwise ENNReal

variable {K F Ω ι : Type} [OpField K] [OpField F] [OpField Ω] [Consts K F] [Infinite ι] {j : K →ₒ Ω} {p : ι → F →ₒ Ω} {T Φ : Set F} {ε μ : ℝ} {m n : ℕ}

def count (p : ι → F →ₒ Ω) (Φ : Set F) (n : ℕ) : ℝ := rankAt p (Infinite.exists_subset_card_eq ι n).choose Φ

variable (h : Grand.Variety.IsGeneric j p)
include h

variable [Countable ι]

end FormsAsCovers.Sheaf.Zero

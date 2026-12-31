import GaussianModel.FormsAsCovers.Sheaf.ZeroEstimate.GenericPoints
import GaussianModel.FormsAsCovers.Sheaf.ZeroEstimate.FactorEntropy

noncomputable section

namespace FormsAsCovers.Sheaf.Zero
open GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Finset MulOpposite
open scoped Pointwise

variable {K F Ω α ι κ : Type} [OpField K] [OpField F] [OpField Ω] [Consts K F] [Fintype ι] [Fintype κ] {T : Set F} {n s : ℕ} {ε δ : ℝ}

theorem Steady.mono {f : α → ℝ} (h : Steady n δ f) (l : δ ≤ ε) : Steady n ε f := fun r A B a b k => h r A B a b fun u m => by linarith [k u m]

end FormsAsCovers.Sheaf.Zero

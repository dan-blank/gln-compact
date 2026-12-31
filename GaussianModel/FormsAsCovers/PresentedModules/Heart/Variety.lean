import GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.TowerFiltration
import GaussianModel.AllRanks.Variety.Product

noncomputable section
namespace FormsAsCovers.Language
open Grand Grand.Variety Filter Topology FormsAsCovers.Tests

variable {K E : Type} [GaussianFoundations.Laurent.OpField K] [AddCommGroup E] [Module ℚ E] {d : ℕ} (X : Variety K E d) {D D' : Val E → ℝ} {Q : ℕ → Val E → ℝ}

theorem vol_mono (l : D ≤ D') : X.vol D ≤ X.vol D' := ENNReal.toReal_mono (by simp [X.Rk_Γ]) (QuaternionForms.Rk.mono_left (X.Γ_mono l))

end FormsAsCovers.Language

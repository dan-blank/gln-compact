import PadicHodgeTheory.DeRham.PeriodRings.Descent
import PadicHodgeTheory.DeRham.LocallyAnalytic.CocycleExpansion

noncomputable section

namespace DeRhamLocal

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable {d : Type} [Fintype d] [DecidableEq d] {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]}

end DeRhamLocal

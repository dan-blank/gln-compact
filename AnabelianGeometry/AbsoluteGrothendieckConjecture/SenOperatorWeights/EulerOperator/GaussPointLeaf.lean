import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionLeafModule
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafForms
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.ConnectionRules

namespace AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m g : ℕ}

variable (M : Dat p) {G : GaussField₂ p g} {c : Fin g → Fin M.h → ℂ_[p]} {b : Fin m → Fin M.h → ℂ_[p]} {w : Fin m → ℤ}

theorem leafCompatibility_at_point (hP : M.IsPt c b w) : leafCompatibility (M.at' G c b w) := leafCompatibility_leafModule M (pt_tan M hP)

end
end AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf

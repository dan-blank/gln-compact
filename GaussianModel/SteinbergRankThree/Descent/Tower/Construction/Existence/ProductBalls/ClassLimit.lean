import GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.Defs
import GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Ideals.Pullback
import GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.HammingThickness
import GaussianModel.RankTwo.Multipliers.Nagata.NefProperty
import GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Growth.ExtensionComparison
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.SmallBalls.Mass
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.ProductBalls.Defs

set_option linter.unusedSectionVars false
namespace RankTwoForms.Hybrid.Origins₃
open GaussianFoundations GaussianFoundations.Galois Maass Multi Filter Topology
variable {A A' L : Multi} {n l : ℕ} [NeZero n] {O : Origins₃ A} {u : ℕ → ℕ} {s : Finset (Fin n)} {B : Ball} {ξ : NS (A.scaled u n)} {t : ℝ}

theorem Small.map (h : O.Small B) (g : A.Hom A') : (O.map g).Small B := fun j => (h j).map _

end RankTwoForms.Hybrid.Origins₃

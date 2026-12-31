import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.TaylorSeries
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.IdempotentImage.ConnectionSections
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.IdempotentImage.ImageIdentities
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafWitness.Radii
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.PadicComplexField
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries

noncomputable section

open Classical

variable {p : ℕ} [Fact p.Prime]

theorem a4_radius_above {r : ℝ} (hr1 : r < 1) : ∃ r' ∈ admissibleNormRadii ℂ_[p] p, r ≤ r' := by
  have hev := (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness.tendsto_levelRadius_one p).eventually (lt_mem_nhds hr1)
  obtain ⟨n, hn⟩ := hev.exists
  exact ⟨_, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness.levelRadius_mem_admissibleNormRadii p (AbsoluteGrothendieck.LeafBundles.LeafBundleExample.complexPadic_norm_prime p) n, hn.le⟩

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U

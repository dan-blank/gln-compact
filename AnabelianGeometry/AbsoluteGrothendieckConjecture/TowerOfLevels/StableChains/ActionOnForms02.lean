import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.TwistedFormWeight

namespace AbsoluteGrothendieck.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X}

theorem sc_sum_emb {m n : ℕ} (ι : Fin m ↪ Fin n) (r : Fin m → ℂ_[p]) (F : Fin n → ℂ_[p]) :
    ∑ j, Function.extend ι r 0 j * F j = ∑ a, r a * F (ι a) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι)) fun j _ hj => ?_, Finset.sum_map]
  · exact Finset.sum_congr rfl fun a _ => by rw [ι.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ (by simpa using hj)]
    simp

end
end AbsoluteGrothendieck.LevelTower.Sc

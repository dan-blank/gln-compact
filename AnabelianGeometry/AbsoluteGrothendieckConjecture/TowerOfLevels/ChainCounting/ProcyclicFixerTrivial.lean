import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.NonzeroMinor02
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.ProcyclicLine02

namespace AbsoluteGrothendieck.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix
noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} 

theorem chainCount_minor {h k c e e' : ℕ} (a b β : Fin h → ℤ_[p]) (t t' : ℤ_[p]) (he : e * e' ∣ c)
    (h1 : ∀ i, (p : ℤ_[p]) ^ k ∣ e * a i - t * β i) (h2 : ∀ i, (p : ℤ_[p]) ^ k ∣ e' * b i - t' * β i) (i j : Fin h) :
    (p : ℤ_[p]) ^ k ∣ (c : ℤ_[p]) * (a i * b j - a j * b i) := by
  obtain ⟨f, rfl⟩ := he
  have := dvd_sub (dvd_add ((h1 i).mul_right (f * (e' * b j))) ((h2 j).mul_left (f * (t * β i))))
    (dvd_add ((h1 j).mul_right (f * (e' * b i))) ((h2 i).mul_left (f * (t * β j))))
  convert this using 1
  push_cast
  ring

end
end AbsoluteGrothendieck.LevelTower.Cn

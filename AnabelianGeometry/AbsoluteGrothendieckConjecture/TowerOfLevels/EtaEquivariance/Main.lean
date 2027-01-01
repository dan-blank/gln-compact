import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaEquivariance.Equivariance

namespace AbsoluteGrothendieck.LevelTower.Xx
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl AbsoluteGrothendieck.LevelTower.Tw
variable {X : Ctx p} {A : Arith X} {T : Pre0 A} 
  

theorem HC_apply_conj₂ {V : Subgroup X.F} {φ : V → ℂ_[p]} (hφ : φ ∈ ContinuousPadicComplexHoms p V) (v w : V) : φ (v * w * v⁻¹) = φ w := by
  have h1 : φ 1 = 0 := by simpa using hφ.2 1 1
  have h2 := hφ.2 v v⁻¹
  rw [mul_inv_cancel, h1] at h2
  rw [hφ.2, hφ.2, add_right_comm, ← h2, zero_add]

end
end AbsoluteGrothendieck.LevelTower.Xx

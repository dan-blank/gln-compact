import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Ramification.Descent02
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Values

namespace AbsoluteGrothendieck.LevelTower.Rm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X}

theorem ramification_lt_one_iff {K : Type} [Field K] (B : ValuationSubring K) (a : K) :
    B.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ B := by
  by_cases ha : a = 0
  · simp [ha]
  · have h0 : 0 < B.valuation a := by
      rw [zero_lt_iff]
      exact (Valuation.ne_zero_iff _).2 ha
    rw [← ValuationSubring.valuation_le_one_iff, Valuation.map_inv, inv_le_one₀ h0]
    simp [ha]

theorem ramification_lt_one_comap {K L : Type} [Field K] [Field L] (B : ValuationSubring L) (g : K →+* L) (r : K) :
    (B.comap g).valuation r < 1 ↔ B.valuation (g r) < 1 := by
  rw [ramification_lt_one_iff, ramification_lt_one_iff, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

end
end AbsoluteGrothendieck.LevelTower.Rm

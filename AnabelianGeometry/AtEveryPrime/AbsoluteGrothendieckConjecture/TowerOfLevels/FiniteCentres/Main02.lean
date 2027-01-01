import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.FiniteCentres.Main02
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.LevelMatrices.BlockCompatibility
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.FiniteCentres.DivisibilitySubgroup02
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.FiniteCentres.DetectingForms
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.FamilyExistence.Main


namespace AbsoluteGrothendieck.LevelTower.Fi
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction AbsoluteGrothendieck.LevelTower.Rm
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def cuspClassNormalisedPointsAtEveryPrime {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) (t : X.F) (e : ℤ_[p] → X.F) : Set (Fin (M.d + 1) → Qb p) :=
  {y | (∃ j0, y j0 = 1) ∧ (∃ b, t * e b * t⁻¹ ∈ M.V ∧ M.ab (t * e b * t⁻¹) ≠ 0) ∧
    ∀ b, t * e b * t⁻¹ ∈ M.V → ∀ j j', algebraMap (Qb p) ℂ_[p] (y j) * form (z.c j') (M.ab (t * e b * t⁻¹)) =
      algebraMap (Qb p) ℂ_[p] (y j') * form (z.c j) (M.ab (t * e b * t⁻¹))}

theorem Z_mv_atEveryPrime {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) {v : X.F} (hv : v ∈ M.V) (t : X.F) (e : ℤ_[p] → X.F) :
    cuspClassNormalisedPointsAtEveryPrime z (v * t) e ⊆ cuspClassNormalisedPointsAtEveryPrime z t e := fun y ⟨h1, ⟨b, hb, h0⟩, h3⟩ => by
  have hb' := (finiteCentre_mv_atEveryPrime M hv t _).1.1 hb
  refine ⟨h1, ⟨b, hb', by rwa [(finiteCentre_mv_atEveryPrime M hv t _).2 hb'] at h0⟩, fun b hb => ?_⟩
  rw [← (finiteCentre_mv_atEveryPrime M hv t _).2 hb]
  exact h3 b ((finiteCentre_mv_atEveryPrime M hv t _).1.2 hb)

end

end AbsoluteGrothendieck.LevelTower.Fi

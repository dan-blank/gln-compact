import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.LocalTheoremUnconditional
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.WeightZero
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroups
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Statement

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection AbsoluteGrothendieck.SurfaceGroupCrossedProduct AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Lc
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
open AbsoluteGrothendieck.L1 (IsCurve1)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}
theorem genusZero_condition_of_noStableProcyclicClass (X : Base p) (h : NoStableMaximalProcyclicClass p X.ρ) : ClosedSurfaceClasses.L0.HasUniformSymmetricWeights p X := by
  obtain ⟨-, ⟨s, -, h1, -, -, h2⟩, -⟩ := SenWeightsSurfaceGroups.weightTheoremNoStableClass_holds p X.H0 X.F X.ρ X.g X.α X.β X.hyp.1 X.hyp.2.1 X.hyp.2.2 h
  exact ⟨s, h2, h1⟩

theorem localTheoremClosedSurfaceGroup_of_nonsplit (h : LocalTheoremForExtension p) : LocalTheoremClosedSurfaceGroup p :=
  ProfiniteSurfaceLocalTheorem.ChainOfTowers.profiniteLocalCriterion_of_theorem_of_converse p _
    (ProfiniteSurfaceLocalTheorem.p2_of_top0 p _ fun hp Γ E _ _ _ _ _ _ π g a b a1 a2 a3 a4 a5 a6 a7 =>
      (h hp Γ E π g a b a1 a2 a3 a4 a5).1 ⟨a6, a7⟩)
    (ProfiniteSurfaceLocalTheorem.converse_of_proPLocalConverse p _ fun hp Γ E _ _ _ _ _ _ π g a b a1 a2 a3 a4 a5 a6 =>
      (h hp Γ E π g a b a1 a2 a3 a4 a5).2 a6)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X

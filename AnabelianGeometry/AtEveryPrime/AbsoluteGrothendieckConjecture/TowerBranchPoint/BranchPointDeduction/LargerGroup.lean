import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointDeduction.LargerGroup
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.FormKillingGenerator
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement


namespace AbsoluteGrothendieck.W82.BranchPointDeduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem pointClassEigensectionValues_of_hypotheses_atEveryPrime (h : InAtEveryPrime p) : PointClassEigensectionValuesAtEveryPrime p := by
  intro X A T M z g B U io h1 h2 h3 h4 h5 h6 h7
  obtain ⟨x, q, a1, a2, a3, a4⟩ := h.c3 X A T M z g B U io h1 h2 h3 h4 h5 h6 h7
  refine ⟨x, q, h7, a1, a2, a3, fun k => ?_, a4⟩
  obtain ⟨w, hw, hw2⟩ := h.c3y X A T M z g B U io x q h1 h2 h3 h4 h5 h7 ⟨a1, a2, a3, a4⟩ k
  refine ⟨w, hw, fun i => ?_⟩
  have := hw2 i
  rw [a3] at this
  simpa [L1.yBAtEveryPrime] using this
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

end

end AbsoluteGrothendieck.W82.BranchPointDeduction

import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ConjugateSectionClasses
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.ClassesOfZeros.ScaledPointExponents
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.Main


namespace AbsoluteGrothendieck.W82.R2
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p}

theorem r2_chain_atEveryPrime {V W : Subgroup X.F} (hc : IsKernelChainAtEveryPrime V W) {m : X.F} (hm : m ∈ V) (hn : m ∉ W) :
    ∃ (M : ModAtEveryPrime X) (k : ℕ) (W0 : Subgroup X.F), M.IsModPowerKernel k W0 ∧ W ≤ W0 ∧ m ∈ M.V ∧ m ∉ W0 := by
  induction hc with
  | refl => exact absurd hm hn
  | step M k W _ _ h3 ih =>
    by_cases h : m ∈ M.V
    · exact ⟨M, k, W, h3, le_rfl, h, hn⟩
    · obtain ⟨M0, k0, W0, a1, a2, a3, a4⟩ := ih h
      exact ⟨M0, k0, W0, a1, fun v hv => a2 ((h3 v).mp hv).1, a3, a4⟩

end

end AbsoluteGrothendieck.W82.R2

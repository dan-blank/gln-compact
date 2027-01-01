import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ModulesAndCusps.CuspSeparationLemmas
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.NonzeroMultiplier
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs

namespace AbsoluteGrothendieck.W82.Md
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sep_idx_atEveryPrime {X : CtxAtEveryPrime p} {W : Subgroup X.F} {N : ℕ} {ci : Fin N → Fin X.n} {ti : Fin N → X.F} {i : Fin N}
    {ca cb : Fin X.n} {ta tb : X.F}
    (ha : ci i = ca ∧ ∃ v ∈ W, ∃ s ∈ Cyc (X.x ca), ta = v * ti i * s)
    (hb : ci i = cb ∧ ∃ v ∈ W, ∃ s ∈ Cyc (X.x cb), tb = v * ti i * s) :
    ∃ g ∈ W, g * (ta * X.x ca * ta⁻¹) * g⁻¹ = tb * X.x cb * tb⁻¹ := by
  obtain ⟨rfl, va, hva, sa, hsa, rfl⟩ := ha
  obtain ⟨rfl, vb, hvb, sb, hsb, rfl⟩ := hb
  have ea : sa * X.x (ci i) * sa⁻¹ = X.x (ci i) := by rw [AbsoluteGrothendieck.TowerFormsPoints.S8.commute_of_mem_cyc₃ hsa, mul_inv_cancel_right]
  have eb : sb * X.x (ci i) * sb⁻¹ = X.x (ci i) := by rw [AbsoluteGrothendieck.TowerFormsPoints.S8.commute_of_mem_cyc₃ hsb, mul_inv_cancel_right]
  refine ⟨vb * va⁻¹, W.mul_mem hvb (W.inv_mem hva), ?_⟩
  rw [show vb * va⁻¹ * (va * ti i * sa * X.x (ci i) * (va * ti i * sa)⁻¹) * (vb * va⁻¹)⁻¹ =
      vb * ti i * (sa * X.x (ci i) * sa⁻¹) * (ti i)⁻¹ * vb⁻¹ by group,
    show vb * ti i * sb * X.x (ci i) * (vb * ti i * sb)⁻¹ =
      vb * ti i * (sb * X.x (ci i) * sb⁻¹) * (ti i)⁻¹ * vb⁻¹ by group, ea, eb]

end

end AbsoluteGrothendieck.W82.Md

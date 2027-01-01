import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ClassesOfZeros.ScaledPointExponents
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.Pigeonhole
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement


namespace AbsoluteGrothendieck.W82.Cm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem cm_beta_inj_atEveryPrime (hcl : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime M) {a : M.B} (h : z.β a = 0) : a = 0 := by
  obtain ⟨e, he, h4⟩ := (hcl X M z).2.1
  have h5 := h4 a
  rw [h, norm_zero] at h5
  by_contra h7
  exact absurd h5 (not_le.mpr (mul_pos he (norm_pos_iff.mpr h7)))

theorem ept_eq_neg_E_atEveryPrime (z : PtAtEveryPrime M) {x : z.G.CC} {q : z.G.De → X.F} (h : z.eta x = - z.G.hy fun δ => M.ab (q δ))
    (j k : Fin (M.d + 1)) : EptAtEveryPrime z q j k = - z.E x j k := by
  simp [EptAtEveryPrime, PtAtEveryPrime.E, h, GaussField₂.frm]

theorem step_V_eq_of_depth_zero_atEveryPrime {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (hk : s.k = 0) : M'.V = M.V := by
  ext v
  rw [s.hV v, hk]
  simp

theorem cm_le_atEveryPrime {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') : M'.V ≤ M.V := fun v hv => ((s.hV v).mp hv).1

theorem cm_scale_c_atEveryPrime (z : PtAtEveryPrime M) (J : Set (Fin (M.d + 1))) (N : ℕ) (j : Fin (M.d + 1)) :
    (z.scale J N).c j = (p : ℂ_[p]) ^ cm_ex J N j • z.c j := by
  simp only [PtAtEveryPrime.scale, cm_ex]
  split_ifs <;> simp

end

end AbsoluteGrothendieck.W82.Cm

import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.Pigeonhole

namespace AbsoluteGrothendieck.W82.Cm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X} {M M' : Mod X}

theorem cm_beta_inj (hcl : ClassesOfPoint p) (z : Pt M) {a : M.B} (h : z.β a = 0) : a = 0 := by
  obtain ⟨e, he, h4⟩ := (hcl X M z).2.1
  have h5 := h4 a
  rw [h, norm_zero] at h5
  by_contra h7
  exact absurd h5 (not_le.mpr (mul_pos he (norm_pos_iff.mpr h7)))

theorem ept_eq_neg_E (z : Pt M) {x : z.G.CC} {q : z.G.De → X.F} (h : z.eta x = - z.G.hy fun δ => M.ab (q δ))
    (j k : Fin (M.d + 1)) : Ept z q j k = - z.E x j k := by
  simp [Ept, Pt.E, h, GaussField₂.frm]

theorem step_V_eq_of_depth_zero {z : Pt M} {z' : Pt M'} (s : Step z z') (hk : s.k = 0) : M'.V = M.V := by
  ext v
  rw [s.hV v, hk]
  simp

theorem cm_le {z : Pt M} {z' : Pt M'} (s : Step z z') : M'.V ≤ M.V := fun v hv => ((s.hV v).mp hv).1

open Classical in
def cm_ex {n : ℕ} (J : Set (Fin n)) (N : ℕ) (j : Fin n) : ℕ := if j ∈ J then 0 else N

theorem cm_scale_c (z : Pt M) (J : Set (Fin (M.d + 1))) (N : ℕ) (j : Fin (M.d + 1)) :
    (z.scale J N).c j = (p : ℂ_[p]) ^ cm_ex J N j • z.c j := by
  simp only [Pt.scale, cm_ex]
  split_ifs <;> simp

end
end AbsoluteGrothendieck.W82.Cm

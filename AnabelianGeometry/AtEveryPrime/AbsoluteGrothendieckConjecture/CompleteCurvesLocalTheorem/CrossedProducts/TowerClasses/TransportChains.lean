import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.TowerClasses.TransportChains
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.LimitForm.ConjugatePoints

open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 (CtxAtEveryPrime PtAtEveryPrime)
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl (cl_beta_add_atEveryPrime)
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0 (ClassesOfPointAtEveryPrime)
open AbsoluteGrothendieck.L0 (Eqv)


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup
  Filter Topology Matrix

noncomputable section
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 (StepAtEveryPrime)
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl (cl_beta_sub_atEveryPrime
  cl_pi_atEveryPrime cl_step_beta_atEveryPrime)
open Classical AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Vt
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {M M' : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z')

theorem cluster_of_equivalent_atEveryPrime (hI : ClassesOfPointAtEveryPrime p) {μ C : ℝ} (hF : s.Fine μ C) {x w : z'.G.CC} {κ : z.G.CC} (hx : z'.Cl x)
    (hw : z'.Cl w) (he : Eqv z'.β x w) (h : s.Clu x κ) : s.Clu w κ := by
  obtain ⟨a, rfl⟩ := he
  obtain ⟨κ0, b, n0, rfl⟩ := h
  obtain ⟨κ1, n1, d1⟩ := hF.2.2.2.1 x hx
  obtain ⟨κ2, n2, d2⟩ := hF.2.2.2.1 _ hw
  have d0 : ‖x - s.φ κ0‖ ≤ μ := (n0.2 κ1 n1.1).trans d1
  have c0 : z.Cl (κ0 + z.β (s.π a)) := by
    unfold PtAtEveryPrime.Cl
    rw [(((hI X M z).2.2.2.2.2.2.1 κ0).2.2.2.1 _ ⟨s.π a, rfl⟩).1]
    exact n0.1
  have d3 : ‖κ2 - (κ0 + z.β (s.π a))‖ ≤ μ := by
    rw [← s.φ_norm, map_sub, map_add]
    have : s.φ κ2 - (s.φ κ0 + s.φ (z.β (s.π a))) =
        -(x + z'.β a - s.φ κ2) + ((x - s.φ κ0) + (z'.β a - s.φ (z.β (s.π a)))) := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rwa [norm_neg]) ?_)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le d0 (cl_step_beta_atEveryPrime s hF.1.le hF.2.2.1 a))
  obtain ⟨c, hc⟩ := hF.2.1 _ _ n2.1 c0 d3
  obtain ⟨d, hd⟩ := cl_pi_atEveryPrime s a
  refine ⟨κ2, c + b - d, n2, ?_⟩
  rw [smul_sub, smul_add, cl_beta_sub_atEveryPrime, cl_beta_add_atEveryPrime, ← hd]
  linear_combination hc

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cl



namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup
  Filter Topology Matrix

noncomputable section
open Classical AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Vt
variable {p : ℕ} [Fact p.Prime]

theorem cl_cg_atEveryPrime (hI : ClassesOfPointAtEveryPrime p) {X : CtxAtEveryPrime p} {M : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) {x u : z.G.CC} (δ : z.G.De) (k : ℕ)
    {c c' a b n : M.B} (h : x + z.β c' = u + z.β c + z.β ((p : ℤ_[p]) ^ k • a)) (h1 : Eqv z.β x (δ.1 x))
    (h2 : u = δ.1 x + z.β n) (h3 : ∀ i, (p : ℤ_[p]) ^ k ∣ z.P x δ i - b i) (i : Fin M.h) :
    (p : ℤ_[p]) ^ k ∣ c' i - (c + b + n) i := by
  have hP : z.β (z.P x δ) = δ.1 x - x := by
    obtain ⟨d, hd⟩ := h1
    exact Classical.epsilon_spec (p := fun a => z.β a = δ.1 x - x) ⟨d, by rw [hd]; ring⟩
  have e : c' = z.P x δ + n + c + (p : ℤ_[p]) ^ k • a := cl_beta_inj_atEveryPrime hI z (by
    rw [cl_beta_add_atEveryPrime, cl_beta_add_atEveryPrime, cl_beta_add_atEveryPrime, hP]
    linear_combination h + h2)
  obtain ⟨d, hd⟩ := h3 i
  refine ⟨d + a i, ?_⟩
  rw [e]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination hd

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cl

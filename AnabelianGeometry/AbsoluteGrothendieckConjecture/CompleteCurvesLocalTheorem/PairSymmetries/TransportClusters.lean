import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Notation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.NormaliserOpenGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.GaloisConjugationTwist
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.NormaliserSymmetry
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.ArithmeticSymmetries
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.LatticeTransport


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_near_add_beta_pow_smul₂ (hCL : ClassesOfPoint p) {X : Ctx p} {M M' : Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z')
    (μ : ℝ) (hS : z.Sep s.k μ) (y : z'.G.CC) (c : z.G.CC) (hc : z.Cl c) (hy : ‖y - s.φ c‖ ≤ μ) :
    ∃ a : M.B, s.Near y (c + z.β ((p : ℤ_[p]) ^ s.k • a)) := by
  have hφ : Continuous s.φ := (AddMonoidHomClass.isometry_of_norm s.φ s.φ_norm).continuous
  have hf : Continuous fun a : M.B => ‖y - s.φ (c + z.β ((p : ℤ_[p]) ^ s.k • a))‖ :=
    (continuous_const.sub (hφ.comp (continuous_const.add
      ((continuous_point_beta z).comp (continuous_const_smul _))))).norm
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  have ha' : ∀ b : M.B, ‖y - s.φ (c + z.β ((p : ℤ_[p]) ^ s.k • a))‖ ≤
      ‖y - s.φ (c + z.β ((p : ℤ_[p]) ^ s.k • b))‖ := fun b => ha (Set.mem_univ b)
  refine ⟨a, ?_, fun κ hκ => ?_⟩
  · have h := (((hCL X M z).2.2.2.2.2.2.1 c).2.2.2.1 (c + z.β ((p : ℤ_[p]) ^ s.k • a)) ⟨_, rfl⟩).1
    unfold Pt.Cl at hc ⊢
    rwa [h]
  · by_cases h : ‖y - s.φ κ‖ ≤ μ
    · have h1 : ‖c - κ‖ ≤ μ := by
        rw [← s.φ_norm, map_sub, show s.φ c - s.φ κ = -(y - s.φ c) + (y - s.φ κ) by ring]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rwa [norm_neg]) h)
      obtain ⟨b, rfl⟩ := hS c κ hc hκ h1
      exact ha' b
    · have h0 := ha' 0
      rw [smul_zero, point_beta_zero₃, add_zero] at h0
      exact h0.trans (hy.trans (not_le.1 h).le)

theorem exists_sym_q_pow_smul_eq {X : Ctx p} {M M' M1 M1' : Mod X} {z : Pt M} {z' : Pt M'} {z1 : Pt M1} {z1' : Pt M1'}
    (s : Step z z') (s1 : Step z1 z1') (y : Sym M M1) (y' : Sym M' M1') (hφ : ∀ v ∈ M'.V, y'.φ v = y.φ v)
    (a : M.B) : ∃ b : M1.B, y.q ((p : ℤ_[p]) ^ s.k • a) = (p : ℤ_[p]) ^ s1.k • b := by
  obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := M.ex
  obtain ⟨w, hw, e⟩ := hP.2.2.2.1 ((p : ℤ_[p]) ^ s.k • a)
  have hw' : w ∈ M'.V := (s.hV w).2 ⟨hw, fun i => ⟨a i, by rw [e]; rfl⟩⟩
  choose b hb using ((s1.hV _).1 (y'.bij.mapsTo hw')).2
  refine ⟨b, funext fun i => ?_⟩
  rw [← e, ← y.hq w hw, ← hφ w hw', hb i]
  rfl

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair

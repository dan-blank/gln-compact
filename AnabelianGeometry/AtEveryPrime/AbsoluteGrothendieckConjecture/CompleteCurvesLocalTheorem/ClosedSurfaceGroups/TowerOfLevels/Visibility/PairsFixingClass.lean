import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Visibility.PairsFixingClass
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.GaussPointClasses
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Classes.PairRange
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Classes.StepClusters
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Visibility.PairsTwistedInvariants


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.Ps
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72

noncomputable section
open AbsoluteGrothendieck.L0 (Eqv)
open AbsoluteGrothendieck.W80.Ps (ps_chi_one)
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z')

include s in
theorem ps_le_atEveryPrime {v : X.F} (hv : v ∈ M'.V) : v ∈ M.V := ((s.hV v).mp hv).1

theorem ps_row_atEveryPrime (D : ps_D_atEveryPrime z' M.V) {v : X.F} (hv : v ∈ M.V) (j : Fin (M.d + 1)) (k : Fin (M'.d + 1)) :
    D.N v (s.ι j) k = (1 : Matrix (Fin (M'.d + 1)) (Fin (M'.d + 1)) ℂ_[p]) (s.ι j) k := by
  refine ps_uniq_atEveryPrime z' (s.ι j) (fun w hw => ?_) k
  obtain ⟨h1, h2⟩ := ps_D_N_atEveryPrime D hv w hw
  rw [← h2, Matrix.one_mulVec]
  simp only [ps_f_atEveryPrime, s.hc]
  rw [← s.hπ _ h1, ← s.hπ _ hw, AbsoluteGrothendieck.W72.Sex.isHom_apply_conj₂ (TowerLatticeConjugation.isHom_ab_and_ab_surjective₂_atEveryPrime M).1 hv (ps_le_atEveryPrime s hw)]

theorem ps_eta_atEveryPrime (hT : TransportPreservesMultiplicityAtEveryPrime p) (D : ps_D_atEveryPrime z' M.V) (g : ps_G_atEveryPrime D) (x : z'.G.CC) (hx : z'.Cl x) (i : Fin M'.h)
    (j : Fin (M.d + 1)) : z'.eta (ps_mp_atEveryPrime D g x) i (s.ι j) =
      twAtEveryPrime z' (D.y g.1.1).q.toLinearMap g.1.2 (fun i0 => z'.eta x i0 (s.ι j)) i := by
  have h := (hT X X M' M' z' z' (ps_tr_atEveryPrime D g) x).2 hx i (s.ι j)
  have hσ : (ps_tr_atEveryPrime D g).y.σ = 1 := (D.conj _ g.2.1).1
  rw [hσ, ps_chi_one, map_one, one_mul, ps_tr_map_atEveryPrime] at h
  rw [h]
  refine Finset.sum_congr rfl fun i0 _ => ?_
  have hN : ∀ k, (ps_tr_atEveryPrime D g).N (s.ι j) k = (1 : Matrix (Fin (M'.d + 1)) (Fin (M'.d + 1)) ℂ_[p]) (s.ι j) k :=
    ps_row_atEveryPrime s D g.2.1 j
  rw [Finset.sum_eq_single (s.ι j)]
  · rw [hN, Matrix.one_apply_eq, map_one, mul_one]
    rfl
  · intro k _ hk
    rw [hN, Matrix.one_apply_ne hk.symm, map_zero, mul_zero]
  · simp

theorem ps_count_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) {μ C : ℝ} (hF : s.Fine μ C) {κ : z.G.CC} (hκ : z.Cl κ) :
    ∃ T : Finset z'.G.CC, T.card ≤ M.R ∧ ∀ x, z'.Cl x → s.Clu x κ → ∃ x0 ∈ T, Eqv z'.β x0 x := by
  classical
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := hF
  obtain ⟨XX', hX'⟩ := (hC X M' z').2.2.2.1
  obtain ⟨-, -, -, ⟨XX, hX⟩, hs, -, hK, -⟩ := hC X M z
  have hr := Fox.range_beta_proj_iff_cong_zero_atEveryPrime M M' s.k s.π s.hV s.hπ z.β
  refine ⟨XX'.filter fun x => s.Clu x κ, ?_, fun x hx hc => ?_⟩
  · obtain ⟨κ0, hκ0, e⟩ := hX.2.2 κ hκ
    have h5 : z.m κ ≤ M.R := by
      rw [((hK κ0).2.2.2.1 κ e).1, ← hs XX hX]
      exact (Finset.single_le_sum (f := z.m) (fun _ _ => Nat.zero_le _) hκ0).trans (Nat.le_succ _)
    refine le_trans ?_ h5
    rw [← (h4 XX' hX' κ hκ).1, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun y hy => hX'.1 y (Finset.mem_filter.mp hy).1
  · obtain ⟨x0, hx0, e⟩ := hX'.2.2 x hx
    refine ⟨x0, Finset.mem_filter.mpr ⟨hx0, ?_⟩, e⟩
    exact (Step.cluster_iff_near₂_atEveryPrime s hC h1 hr (h3 x0 (hX'.1 x0 hx0)) hκ).mpr
      (Step.st_nr_atEveryPrime s h0.le h2 ((Step.cluster_iff_near₂_atEveryPrime s hC h1 hr (h3 x hx) hκ).mp hc) (Eta.et_symm_atEveryPrime z' e))

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.Ps

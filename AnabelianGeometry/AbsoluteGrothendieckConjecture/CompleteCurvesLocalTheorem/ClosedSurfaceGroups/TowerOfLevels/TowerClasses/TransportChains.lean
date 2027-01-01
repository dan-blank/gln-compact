import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointExistence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.TowerClasses.UltrafilterLimits
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.LimitForm.ConjugatePoints

open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 (Ctx Pt)
open AbsoluteGrothendieck.L0 (Eqv)


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
open Classical AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Nl AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Vt
variable {p : ℕ} [Fact p.Prime]

theorem cl_eqv_symm {X : Ctx p} {M : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X} (z : Pt M) {x y : z.G.CC} (h : Eqv z.β x y) : Eqv z.β y x := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨0 - a, by rw [cl_beta_sub, cl_beta_zero]; ring⟩

theorem cl_eqv_trans {X : Ctx p} {M : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X} (z : Pt M) {x y w : z.G.CC} (h : Eqv z.β x y) (h' : Eqv z.β y w) :
    Eqv z.β x w := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a + b, by rw [cl_beta_add]; ring⟩

variable {X : Ctx p} {A : Arith X.toBase} (Φ : Fam A)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 (Step)
open AbsoluteGrothendieck.L0 (form)
open AbsoluteGrothendieck.LevelTower.Cl (cl_form_le cl_theta)
open Classical AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Nl AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Vt
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {M M' : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z')

theorem cl_step_beta {μ : ℝ} (h0 : 0 ≤ μ)
    (hc : ∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ) (a : M'.B) : ‖z'.β a - s.φ (z.β (s.π a))‖ ≤ μ := by
  have h1 : s.φ (z.β (s.π a)) = ∑ l ∈ Finset.univ.map s.ι, z'.G.θ l * z'.G.io (form (z'.c l) a) := by
    rw [Finset.sum_map, Pt.β, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, s.φ_θ, s.mapCompEmbedding, s.hc]
  rw [h1, Pt.β, ← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map s.ι)), add_sub_cancel_right]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun l hl => ?_
  rw [norm_mul, cl_theta, one_mul, z'.G.io_norm]
  refine cl_form_le _ _ h0 (hc l ?_)
  rintro ⟨j, rfl⟩
  simp at hl

theorem cl_pi (a : M'.B) : ∃ d : M.B, s.π a = (p : ℤ_[p]) ^ s.k • d := by
  obtain ⟨w, hw, rfl⟩ := exists_mem_ab_eq₃ M' a
  choose d hd using ((s.hV w).1 hw).2
  exact ⟨d, (s.hπ w hw).symm.trans (funext hd)⟩

theorem cl_q_conj {v : X.F} (hv : v ∈ M.V) (y : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Sym M M) (hy : y.Conj v) (a : M.B) : y.q a = a := by
  obtain ⟨w, hw, rfl⟩ := exists_mem_ab_eq₃ M a
  rw [← y.hq w hw, hy.2 w hw, ab_conj_of_mem₂ M hv hw]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 (ClassesOfPoint)
open Classical AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Nl AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Vt
variable {p : ℕ} [Fact p.Prime]

theorem cl_eq_eqv {X : Ctx p} {M : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X} (z : Pt M) {w u : z.G.CC} {c c' a : M.B}
    (h : w + z.β c' = u + z.β c + z.β a) : Eqv z.β u w :=
  ⟨c + a - c', by rw [cl_beta_sub, cl_beta_add]; linear_combination h⟩

theorem cl_fix {X : Ctx p} {M : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X} (z : Pt M) {x u : z.G.CC} (δ : z.G.De) {n : M.B}
    (h1 : Eqv z.β x (δ.1 x)) (h2 : u = δ.1 x + z.β n) : Eqv z.β x u := cl_eqv_trans z h1 ⟨n, h2⟩

theorem cl_cg (hI : ClassesOfPoint p) {X : Ctx p} {M : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X} (z : Pt M) {x u : z.G.CC} (δ : z.G.De) (k : ℕ)
    {c c' a b n : M.B} (h : x + z.β c' = u + z.β c + z.β ((p : ℤ_[p]) ^ k • a)) (h1 : Eqv z.β x (δ.1 x))
    (h2 : u = δ.1 x + z.β n) (h3 : ∀ i, (p : ℤ_[p]) ^ k ∣ z.P x δ i - b i) (i : Fin M.h) :
    (p : ℤ_[p]) ^ k ∣ c' i - (c + b + n) i := by
  have hP : z.β (z.P x δ) = δ.1 x - x := by
    obtain ⟨d, hd⟩ := h1
    exact Classical.epsilon_spec (p := fun a => z.β a = δ.1 x - x) ⟨d, by rw [hd]; ring⟩
  have e : c' = z.P x δ + n + c + (p : ℤ_[p]) ^ k • a := cl_beta_inj hI z (by
    rw [cl_beta_add, cl_beta_add, cl_beta_add, hP]
    linear_combination h + h2)
  obtain ⟨d, hd⟩ := h3 i
  refine ⟨d + a i, ?_⟩
  rw [e]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination hd

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl

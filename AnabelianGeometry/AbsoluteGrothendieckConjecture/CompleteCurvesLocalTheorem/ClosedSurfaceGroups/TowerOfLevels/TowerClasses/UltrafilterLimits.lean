import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointExistence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Tower

open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 (ClassesOfPoint Ctx Mod Pt Step)


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.L0 (form)
variable {p : ℕ} [Fact p.Prime]

theorem cl_beta_add {X : Ctx p} {M : Mod X} (z : Pt M) (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp only [Pt.β, form, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add]

theorem cl_beta_sub {X : Ctx p} {M : Mod X} (z : Pt M) (a b : M.B) : z.β (a - b) = z.β a - z.β b := by
  have h := cl_beta_add z (a - b) b
  rw [sub_add_cancel] at h
  rw [h]; ring

theorem cl_beta_zero {X : Ctx p} {M : Mod X} (z : Pt M) : z.β 0 = 0 := by
  have h := cl_beta_sub z 0 0
  rwa [sub_self, sub_self] at h

theorem cl_beta_inj (hI : ClassesOfPoint p) {X : Ctx p} {M : Mod X} (z : Pt M) {a b : M.B} (h : z.β a = z.β b) :
    a = b := by
  obtain ⟨-, ⟨c, hc, hb⟩, -⟩ := hI X M z
  have h1 := hb (a - b)
  rw [cl_beta_sub, h, sub_self, norm_zero] at h1
  have h2 : ‖a - b‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (a - b)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h2)

section Sc0
variable {X : Ctx p} {M : Mod X} (z : Pt M) (e : Fin (M.d + 1) → ℕ) (he : ∀ j, e j = 0)
include he

theorem cl_sc_c : (sc z e).c = z.c := by
  funext l; simp [sc, he]
theorem cl_sc_beta : (sc z e).β = z.β := by
  funext a; simp only [Pt.β]; rw [cl_sc_c z e he]; rfl
theorem cl_sc_eta : (sc z e).eta = z.eta := by
  funext x
  show (sc z e).G.hy ((sc z e).G.PP (sc z e).β x) = _
  rw [cl_sc_beta z e he]; rfl
theorem cl_sc_m : (sc z e).m = z.m := by
  obtain ⟨c, h1, h2, G⟩ := z
  have h : (fun l => (p : ℂ_[p]) ^ e l • c l) = c := cl_sc_c ⟨c, h1, h2, G⟩ e he
  have key : ∀ c' h1' h2', c' = c → Pt.m (M := M) ⟨c', h1', h2', G⟩ = Pt.m (M := M) ⟨c, h1, h2, G⟩ := by
    rintro _ _ _ rfl
    rfl
  exact key _ _ _ h
theorem cl_sc_E : (sc z e).E = z.E := by
  funext x j k
  show (sc z e).G.frm ((sc z e).c j) (fun i => (sc z e).eta x i k) = _
  rw [cl_sc_c z e he, cl_sc_eta z e he]; rfl
theorem cl_sc_Cl : (sc z e).Cl = z.Cl := by
  funext x; simp only [Pt.Cl]; rw [cl_sc_m z e he]
theorem cl_sc_Reps : (sc z e).Reps = z.Reps := by
  funext XX; simp only [Pt.Reps]; rw [cl_sc_Cl z e he, cl_sc_beta z e he]; rfl
theorem cl_sc_At : (sc z e).BlockHasPointAt = z.BlockHasPointAt := by
  funext x y; simp only [Pt.BlockHasPointAt]; rw [cl_sc_eta z e he, cl_sc_E z e he]; rfl
theorem cl_sc_etaAt : (sc z e).etaAt = z.etaAt := by
  funext XX y i k
  unfold Pt.etaAt
  rw [cl_sc_At z e he, cl_sc_m z e he, cl_sc_eta z e he]; rfl
theorem cl_sc_Vis : (sc z e).IsVisiblePoint₂ = z.IsVisiblePoint₂ := by
  funext y
  show (y ≠ 0 ∧ ∃ XX : Finset z.G.CC, (sc z e).Reps XX ∧ (sc z e).etaAt XX y ≠ 0) = _
  rw [cl_sc_Reps z e he, cl_sc_etaAt z e he]; rfl
theorem cl_sc_eq : sc z e = z := by
  obtain ⟨c, cw, ci, G⟩ := z
  simp only [sc]
  congr 1
  funext l; simp [he]
end Sc0

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]

section St
variable {X : Ctx p} {M M' : Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z')

theorem cluster_add_beta_pow_smul {x' : z'.G.CC} {κ : z.G.CC} (h : s.Clu x' κ) (a : M.B) :
    s.Clu x' (κ + z.β ((p : ℤ_[p]) ^ s.k • a)) := by
  obtain ⟨κ0, a1, h1, rfl⟩ := h
  refine ⟨κ0, a1 + a, h1, ?_⟩
  rw [smul_add, cl_beta_add]; ring

theorem exists_eq_add_beta_of_cluster₂ {μ C : ℝ} (hF : s.Fine μ C) {x' : z'.G.CC} {κ1 κ2 : z.G.CC} (hc : z'.Cl x')
    (h1 : s.Clu x' κ1) (h2 : s.Clu x' κ2) : ∃ a : M.B, κ2 = κ1 + z.β ((p : ℤ_[p]) ^ s.k • a) := by
  obtain ⟨κ0, a1, n1, rfl⟩ := h1
  obtain ⟨κ0', a2, n2, rfl⟩ := h2
  obtain ⟨κ, nκ, hκ⟩ := hF.2.2.2.1 x' hc
  have d1 : ‖x' - s.φ κ0‖ ≤ μ := (n1.2 κ nκ.1).trans hκ
  have d2 : ‖x' - s.φ κ0'‖ ≤ μ := (n2.2 κ nκ.1).trans hκ
  have d3 : ‖κ0 - κ0'‖ ≤ μ := by
    rw [← s.φ_norm, map_sub]
    have : s.φ κ0 - s.φ κ0' = -(x' - s.φ κ0) + (x' - s.φ κ0') := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ d2)
    rwa [norm_neg]
  obtain ⟨a3, ha3⟩ := hF.2.1 κ0 κ0' n1.1 n2.1 d3
  refine ⟨a3 + a2 - a1, ?_⟩
  rw [ha3, smul_sub, smul_add, cl_beta_sub, cl_beta_add]; ring

theorem cl_cnt (hI : ClassesOfPoint p) {μ C : ℝ} (hF : s.Fine μ C) {n n' : ℕ} (R : Fin n → z.G.CC)
    (R' : Fin n' → z'.G.CC) (hR : Function.Injective R) (hRs : z.Reps (Finset.univ.image R))
    (hR' : Function.Injective R') (hRs' : z'.Reps (Finset.univ.image R'))
    (par : Fin n' → Fin n) (clu : Fin n' → M.B) (hc : ∀ x', s.Clu (R' x') (R (par x') + z.β (clu x')))
    (x : Fin n) (b : M.B) :
    ∑ x' ∈ Finset.univ.filter (fun x' => par x' = x ∧ ∀ i, (p : ℤ_[p]) ^ s.k ∣ clu x' i - b i), z'.m (R' x') =
      z.m (R x) := by
  have hEq := ((hI X M z).2.2.2.2.2.2.1 (R x)).2.2.2.1 (R x + z.β b) ⟨b, rfl⟩
  have hκ : z.Cl (R x + z.β b) := by
    show 0 < z.m _
    rw [hEq.1]; exact hRs.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have hsum := (hF.2.2.2.2.1 _ hRs' _ hκ).1
  rw [Finset.sum_filter, Finset.sum_image (fun a _ b _ h => hR' h)] at hsum
  rw [Finset.sum_filter, ← hEq.1, ← hsum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  have hcl' : z'.Cl (R' x') := hRs'.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ x'))
  have key : s.Clu (R' x') (R x + z.β b) ↔ par x' = x ∧ ∀ i, (p : ℤ_[p]) ^ s.k ∣ clu x' i - b i := by
    constructor
    · intro h
      obtain ⟨a, ha⟩ := exists_eq_add_beta_of_cluster₂ s hF hcl' h (hc x')
      have e1 : R (par x') = R x + z.β (b + (p : ℤ_[p]) ^ s.k • a - clu x') := by
        rw [cl_beta_sub, cl_beta_add]; linear_combination ha
      have hx : R x = R (par x') := hRs.2.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)) _
        (Finset.mem_image_of_mem _ (Finset.mem_univ (par x'))) ⟨_, e1⟩
      have hx' : par x' = x := (hR hx).symm
      refine ⟨hx', fun i => ⟨a i, ?_⟩⟩
      rw [hx'] at ha
      have e2 : z.β (clu x') = z.β (b + (p : ℤ_[p]) ^ s.k • a) := by
        rw [cl_beta_add]; linear_combination ha
      rw [cl_beta_inj hI z e2]
      simp [Pi.smul_apply, smul_eq_mul]
    · rintro ⟨hx, hd⟩
      choose d hd using hd
      have hb : b = clu x' + (p : ℤ_[p]) ^ s.k • (-d) := funext fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        linear_combination -(hd i)
      have h3 := cluster_add_beta_pow_smul s (hc x') (-d)
      rw [hx] at h3
      convert h3 using 1
      rw [hb, cl_beta_add]; ring
  simp only [key]
end St

variable {X : Ctx p} {A : Arith X.toBase} (Φ : Fam A)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.LevelTower.Cl (cl_form_single)
open Classical
variable {p : ℕ} [Fact p.Prime]

theorem cl_frm_ι {X : Ctx p} {M M' : Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z') (j : Fin (M.d + 1))
    (y : Fin M'.h → z'.G.CC) : z'.G.frm (z'.c (s.ι j)) y = ∑ i, z'.G.io (z.c j i) * s.πC y i := by
  have h1 : ∀ i', z'.c (s.ι j) i' = ∑ i, GaussFieldAbelConverse.zc p (s.π (Pi.single i' 1) i) * z.c j i := fun i' => by
    rw [← cl_form_single (z'.c (s.ι j)) i', s.hc]; rfl
  simp only [AbsoluteGrothendieck.L0.GaussField₂.frm, Step.πC, h1, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, AbsoluteGrothendieck.L0.GaussField₂.zp, RingHom.comp_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

theorem cl_frm_φ {X : Ctx p} {M M' : Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z') (c : Fin M.h → ℂ_[p])
    (y : Fin M.h → z.G.CC) : s.φ (z.G.frm c y) = ∑ i, z'.G.io (c i) * s.φ (y i) := by
  simp only [AbsoluteGrothendieck.L0.GaussField₂.frm, map_sum, map_mul, s.mapCompEmbedding]

variable {X : Ctx p} {A : Arith X.toBase} (Φ : Fam A)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl

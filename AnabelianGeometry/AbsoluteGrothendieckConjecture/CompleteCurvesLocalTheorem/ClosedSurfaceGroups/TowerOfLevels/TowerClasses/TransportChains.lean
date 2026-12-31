import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.TowerClasses.UltrafilterLimits
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.LimitForm.ConjugatePoints

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
open Classical AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Nl AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Vt
variable {p : ℕ} [Fact p.Prime]

theorem cl_eqv_symm {X : Ctx p} {M : L0.Mod X} (z : Pt M) {x y : z.G.CC} (h : Eqv z.β x y) : Eqv z.β y x := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨0 - a, by rw [cl_beta_sub, cl_beta_zero]; ring⟩

theorem cl_eqv_trans {X : Ctx p} {M : L0.Mod X} (z : Pt M) {x y w : z.G.CC} (h : Eqv z.β x y) (h' : Eqv z.β y w) :
    Eqv z.β x w := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a + b, by rw [cl_beta_add]; ring⟩

variable {X : Ctx p} {A : Arith X.toBase} (Φ : Fam A)

theorem cl_sym (hI : In p) (l : ℕ) {v : X.F} (hv : v ∈ Φ.V 0) (t : ℕ) : ∃ y : Sym (Φ.M l) (Φ.M l), y.Conj v ∧
    y.Lat (Φ.zt t l) (Φ.zt t l) (Φ.N l (SemidirectProduct.inl v)) := by
  have he := (inl_mem_iff_mem_levelSubgroup_zero Φ.toSc v).2 hv
  have he' := (inl_mem_iff_mem_levelSubgroup_zero Φ.toSc v⁻¹).2 (inv_mem hv)
  obtain ⟨y, hy⟩ := (hI.pair.2 X (Φ.M l)).1 v (Φ.full l) fun w =>
    ⟨fun hw => by simpa only [semidirect_conj_inl] using (Φ.N_eq l _ he w hw).1, fun hw => by
      have := (Φ.N_eq l _ he' _ hw).1
      rw [semidirect_conj_inl] at this
      simpa [mul_assoc] using this⟩
  exact ⟨y, hy, lat_approximant_levelMatrix Φ.toAp t l he y hy.1 fun w hw => (hy.2 w hw).trans (semidirect_conj_inl v w).symm⟩

theorem cl_chain (hI : In p) (i : ℕ) {v : X.F} (hv : v ∈ Φ.V i) (t : ℕ) (δ : (Φ.z i).G.De) :
    ∃ c : ∀ l, Tr (Φ.zt t l) (Φ.zt t l), (∀ l, (c l).y.Conj v ∧ (c l).N = Φ.N l (SemidirectProduct.inl v)) ∧
      (∀ x, (c i).γ x = δ.1 x) ∧ (∀ x : (Φ.zt t i).G.CC, (c i).map x =
        (show (Φ.zt t i).G.De from δ).1 x + (Φ.zt t i).β ((Φ.M i).ab v)) ∧
      ∀ l, i ≤ l → (Φ.st t l).Compat (Φ.st t l) (c l) (c (l + 1)) := by
  have hv0 : v ∈ Φ.V 0 := levelSubgroup_le_zero₃ Φ.toSc i hv
  have he := (inl_mem_iff_mem_levelSubgroup_zero Φ.toSc v).2 hv0
  obtain ⟨T0, b1, b2, b3, b4⟩ := ((hI.pair.2 X (Φ.M i)).2.2 (Φ.zt t i)).1 v hv δ
  obtain ⟨c, c1, c2⟩ := cl_rec
    (α := fun l => {T : Tr (Φ.zt t l) (Φ.zt t l) // T.y.Conj v ∧ T.N = Φ.N l (SemidirectProduct.inl v)}) i
    (fun l => by
      obtain ⟨y, y1, y2⟩ := cl_sym Φ hI l hv0 t
      obtain ⟨T, t1, t2⟩ := hI.pair.1 X X _ _ _ _ y _ y2
      exact ⟨⟨T, t1 ▸ y1, t2⟩⟩)
    ⟨T0, b1, b2.trans (levelMatrix_inl_eq_one₃ Φ.toSc i hv).symm⟩
    (fun l T T' => (Φ.st t l).Compat (Φ.st t l) T.1 T'.1)
    (fun l T => by
      obtain ⟨y, y1, y2⟩ := cl_sym Φ hI (l + 1) hv0 t
      obtain ⟨T', t1, t2, t3⟩ := (((hI.pair.2 X (Φ.M l)).2.2 (Φ.zt t l)).2 _ _ _ _ _ _ (Φ.st t l) (Φ.st t l)).1
        T.1 y _ (y1.1.trans T.2.1.1.symm)
        (fun w hw => (y1.2 w hw).trans (T.2.1.2 w (levelSubgroup_succ_le₃ Φ.toSc l hw)).symm) y2 (Φ.N_blk l _ he)
      exact ⟨⟨T', t1 ▸ y1, t2⟩, t3⟩)
  refine ⟨fun l => (c l).1, fun l => (c l).2, ?_, ?_, c2⟩
  · simp only [c1]; exact b3
  · simp only [c1]; exact b4

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
open Classical AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Nl AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Vt
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {M M' : L0.Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z')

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

theorem cluster_of_eqv₃ (hI : ClassesOfPoint p) {μ C : ℝ} (hF : s.Fine μ C) {x w : z'.G.CC} {κ : z.G.CC} (hx : z'.Cl x)
    (hw : z'.Cl w) (he : Eqv z'.β x w) (h : s.Clu x κ) : s.Clu w κ := by
  obtain ⟨a, rfl⟩ := he
  obtain ⟨κ0, b, n0, rfl⟩ := h
  obtain ⟨κ1, n1, d1⟩ := hF.2.2.2.1 x hx
  obtain ⟨κ2, n2, d2⟩ := hF.2.2.2.1 _ hw
  have d0 : ‖x - s.φ κ0‖ ≤ μ := (n0.2 κ1 n1.1).trans d1
  have c0 : z.Cl (κ0 + z.β (s.π a)) := by
    unfold Pt.Cl
    rw [(((hI X M z).2.2.2.2.2.2.1 κ0).2.2.2.1 _ ⟨s.π a, rfl⟩).1]
    exact n0.1
  have d3 : ‖κ2 - (κ0 + z.β (s.π a))‖ ≤ μ := by
    rw [← s.φ_norm, map_sub, map_add]
    have : s.φ κ2 - (s.φ κ0 + s.φ (z.β (s.π a))) =
        -(x + z'.β a - s.φ κ2) + ((x - s.φ κ0) + (z'.β a - s.φ (z.β (s.π a)))) := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rwa [norm_neg]) ?_)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le d0 (cl_step_beta s hF.1.le hF.2.2.1 a))
  obtain ⟨c, hc⟩ := hF.2.1 _ _ n2.1 c0 d3
  obtain ⟨d, hd⟩ := cl_pi s a
  refine ⟨κ2, c + b - d, n2, ?_⟩
  rw [smul_sub, smul_add, cl_beta_sub, cl_beta_add, ← hd]
  linear_combination hc

theorem cl_q_conj {v : X.F} (hv : v ∈ M.V) (y : Sym M M) (hy : y.Conj v) (a : M.B) : y.q a = a := by
  obtain ⟨w, hw, rfl⟩ := exists_mem_ab_eq₃ M a
  rw [← y.hq w hw, hy.2 w hw, ab_conj_of_mem₂ M hv hw]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
open Classical AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Nl AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Vt
variable {p : ℕ} [Fact p.Prime]

theorem cl_eq_eqv {X : Ctx p} {M : L0.Mod X} (z : Pt M) {w u : z.G.CC} {c c' a : M.B}
    (h : w + z.β c' = u + z.β c + z.β a) : Eqv z.β u w :=
  ⟨c + a - c', by rw [cl_beta_sub, cl_beta_add]; linear_combination h⟩

theorem cl_fix {X : Ctx p} {M : L0.Mod X} (z : Pt M) {x u : z.G.CC} (δ : z.G.De) {n : M.B}
    (h1 : Eqv z.β x (δ.1 x)) (h2 : u = δ.1 x + z.β n) : Eqv z.β x u := cl_eqv_trans z h1 ⟨n, h2⟩

theorem cl_cg (hI : ClassesOfPoint p) {X : Ctx p} {M : L0.Mod X} (z : Pt M) {x u : z.G.CC} (δ : z.G.De) (k : ℕ)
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
end

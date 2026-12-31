import GaussianModel.Foundations.Graphs.SubspaceDrift
import GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace GaussianFoundations.Graphs
open Lin.Sub Sheaf Filter Topology MeasureTheory ProbabilityTheory
variable {L : Lin} [World L] {Z : Flow} {ι α : Type} [Finite ι] [Finite α]

def convPow (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => μ
  | j + 1 => convPow μ j ∗ μ

variable [Sheaves L] [Places L] [RegularDivisors L] (c : Curve L Z) [MovingDivisors c] [Graphs c] [GraphHeights c] {Y : L.Sub ι}

theorem exists_thin (e : c.Expr Y) (o : On c.σ.sitesᶜ Y) (u : Z) (k : ℕ) {η : ℝ} (hη : 0 < η) : ∃ D : c.Div, 0 < D.mass ∧ D.mass ≤ 1 ∧ Bdl (D.K k) ∧
    ht (D.K k) ≤ (Z.exp u * k + η) * D.mass ∧ exc (c.σ.Γ k (sheaf Y)) ((D.K k).left ι ⊔ (c.tr u Y).right _) ≤ η * D.mass := by
  have a := c.alg_of_expr e
  obtain ⟨δ, hδ, small⟩ := c.exists_drift_le a hη
  obtain ⟨t, l, l', s⟩ := c.S.exists_bump (Metric.ball_mem_nhds 1 hδ)
  have p := c.S.isProfile_bump l
  have μ0 := c.S.integral_bump_pos l l'
  obtain ⟨M, hM⟩ := (c.S.continuous_bump l).bddAbove_range_of_hasCompactSupport p.compact
  have ev C {x : ℝ} (h : 0 < x) : ∀ᶠ h in 𝓝 0, h * C < x := ((continuous_mul_const C).tendsto' 0 0 (by simp)).eventually_lt_const h
  obtain ⟨h, h0, h1, h2, h3⟩ := ((ev M hδ).and ((ev (∫ σ, c.S.bump t σ) one_pos).and (ev (Z.exp u * 450 * c.S.C₀ ^ 2) (mul_pos hη μ0)))).exists_gt
  have p := (p.shift u).smul h0.le
  have m : (c.graph (h • Z.shift u (c.S.bump t))).mass = h * ∫ σ, c.S.bump t σ := by simp [c.mass_graph p, integral_const_mul]
  have H := GraphHeights.out (c := c) (k := k) u l l' h0 k.cast_nonneg le_rfl
  simp only [Sections.T_self, inf_top_eq] at H
  refine ⟨_, m ▸ mul_pos h0 μ0, m ▸ h2.le, H.1, H.2.trans (by rw [m]; nlinarith), ?_⟩
  rw [c.mass_graph p]
  refine c.exc_sections_le_of_drift_le a (c.alg_tr u a) (c.isBundle_of_expr e) o (c.on_tr u o) p (fun σ q => ?_) k
  rw [c.tr_tr]
  refine small _ ?_ _ ((mul_le_mul_of_nonneg_left (hM ⟨_, rfl⟩) h0.le).trans h1.le)
  rw [← dist_inv_inv]; simpa using s (subset_tsupport _ (pos_of_mul_pos_right q h0.le).ne')

theorem exists_power (e : c.Expr Y) (j : ℕ) : ∃ (κ : Type) (_ : Finite κ) (X : L.Sub κ), c.Expr X ∧ On c.σ.sitesᶜ X ∧ rk X = rk Y ^ (j + 1) ∧
    ∀ u, slopes ⊥ (c.tr u X) = convPow (slopes ⊥ (c.tr u Y)) j := by
  have s {ι : Type} [Finite ι] {Y : L.Sub ι} (e : c.Expr Y) u : IsSubbundlePair ⊥ (c.tr u Y) := ⟨Bdl.bot, c.isBundle_of_expr (c.expr_tr u e), bot_le⟩
  have copy g u : slopes ⊥ (c.tr u (perm g Y)) = slopes ⊥ (c.tr u Y) := by simpa using slopes_perm g (s e u)
  induction j with
  | zero => obtain ⟨g, o⟩ := exists_on_compl c.σ.countable Y; exact ⟨_, ‹_›, _, Constants.expr_perm g e, o, by simp, copy g⟩
  | succ j ih =>
    obtain ⟨κ, _, X, x, o, r, h⟩ := ih
    obtain ⟨S, n, oS⟩ := exists_on X
    obtain ⟨g, o'⟩ := exists_on_compl (n.union c.σ.countable) Y
    have p : On Sᶜ (perm g Y) := On.mono o' (by simp)
    have e' := Constants.expr_perm g e
    refine ⟨_, inferInstance, X.tens (perm g Y), c.Expr.tens x e', (On _).tens o (On.mono o' (by simp)), by rw [rk_tens ⟨S, oS, p⟩, r, Emb.rk_eq, ← pow_succ], fun u => ?_⟩
    rw [PHom.map_tens _ (c.alg_of_expr x) (c.alg_of_expr e'), convPow, ← h, ← copy g,
      ← (adds_tens_sub (s x u) (s e' u).2 ⟨S, (On _).prod (Class.bot _) (c.on_tr u oS), c.on_tr u p⟩).slopes_eq]; simp

end GaussianFoundations.Graphs

import GaussianModel.Foundations.Moduli.Regular.Jumps
import GaussianModel.MaassForms.RichFields.SiteRelations
import GaussianModel.MaassForms.RichFields.CauchyCriterion

noncomputable section
namespace Maass.Legs.Frozen
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Filter Topology Rules
open GaussianFoundations.Fibres (corank sec)

variable {L Ω : Lin} [Tensor Ω] {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {ε : ℝ}

def far (Z : Flow) : Filter Z := comap Z.pos atTop

instance : (far Z).NeBot := NeBot.comap_of_surj inferInstance fun t => ⟨_, Z.pos_real t⟩

theorem exists_spread {p : Z → Prop} (h : ∃ᶠ u in far Z, p u) :
    ∃ z : ℕ → Z, (∀ n, p (z n)) ∧ Pairwise fun i j => ∀ s t, dist s (z i) ≤ 1 → dist t (z j) ≤ 1 → Z.pos (s⁻¹ * t) ≠ 0 := by
  obtain ⟨z, a, b⟩ := exists_seq_of_forall_finset_exists p (fun a b => Z.pos a + 2 < Z.pos b) fun s _ =>
    (h.and_eventually (s.eventually_all.2 fun a _ => tendsto_comap.eventually_gt_atTop _)).exists
  refine ⟨z, a, fun i j n s t d d' e => ?_⟩
  replace d := abs_le.1 ((Z.abs_pos_sub_le ..).trans d); replace d' := abs_le.1 ((Z.abs_pos_sub_le ..).trans d')
  rw [Z.pos_mul, Z.pos_inv] at e
  obtain l | l := n.lt_or_gt <;> linarith [b _ _ l]

theorem exists_off [Sited L] (c : S.Countable) (X : L.Sub ι) (Y : Ω.Sub κ) : ∃ g, On Sᶜ (perm g X) ∧ On Sᶜ (perm g Y) := by
  obtain ⟨A, a, x⟩ := exists_on X; obtain ⟨B, b, y⟩ := exists_on Y
  obtain ⟨g, d⟩ := Site.exists_disjoint (a.union b) c
  exact ⟨g, On.mono (On.image (On.inl x) g) d.subset_compl_left, On.mono (On.image (On.inr y) g) d.subset_compl_left⟩

theorem abs_excess_sub_le₄ (A B A' B' : Ω.Sub ι) : |exc A B - exc A' B'| ≤ dist A A' + dist B B' := by
  rw [abs_le, dist_eq_excess_add_excess, dist_eq_excess_add_excess]
  constructor <;> linarith [excess_triangle₄ A A' B, excess_triangle₄ A' B' B, excess_triangle₄ A' A B', excess_triangle₄ A B B', exc_nonneg A A', exc_nonneg A' A,
    exc_nonneg B B', exc_nonneg B' B]

theorem layer {G : Ω.Sub (κ × ι)} {K K' N : Ω.Sub κ} {X Y : Ω.Sub ι} (g : G ≤ K.left ι) (l : K' ≤ K) (k : On S K) (k' : On S K') (n : On S N)
    (x : On Sᶜ X) (y : On Sᶜ Y) : exc K (N ⊔ K') * exc X Y + exc G (K'.left ι) ≤
      exc G ((N ⊔ K').left ι ⊔ Y.right κ) + exc G (K'.left ι ⊔ X.right κ) + exc K K' * rk X := by
  have a := excess_triangle₄ (K.tens X) (G ⊔ K'.left ι) ((N ⊔ K').left ι ⊔ Y.right κ)
  grw [Galois.excess_tensor₂ k (Class.sup _ n k') x y, excess_sup_le₂, (excess_eq_zero₂ (a := K'.left ι)).2 (le_sup_of_le_left (by gcongr; simp))] at a
  have b := Galois.excess_tensor₂ k k' x (Class.bot _)
  rw [right_bot, sup_bot_eq, excess_bot₂] at b
  have d := excess_inf_le₂ G (K.left ι) (X.right κ ⊔ K'.left ι)
  rw [excess_eq_zero₂.2 g, ← inf_sup_assoc_of_le _ (by gcongr), sup_comm (X.right κ), ← tens] at d
  have e : exc (K.tens X) (G ⊔ K'.left ι) + exc G (K'.left ι) = exc G (K.tens X ⊔ K'.left ι) + exc (K.tens X) (K'.left ι) := by
    simp [exc, sup_left_comm]
  linarith

variable [World L] [Sheaves L] [Places L] {c : Curve L Z} {X X' : L.Sub ι} {Y : Ω.Sub ι}

theorem values_of_low {A : L.Sub Unit} (a : c.Alg A) (b : Bdl A) (o : On c.σ.sitesᶜ A) (e : 0 < ε) :
    ∃ δ > 0, ∀ {α Y η}, IsProfile α → (∀ z, α z ≤ δ) → c.Alg Y → On c.σ.sitesᶜ Y → (∀ z, α z ≠ 0 → exc (c.tr z A) Y ≤ η) →
      ∀ k, exc (sec c.σ k A) (c.K k α ⊔ Y.pow _) ≤ (ε + η) * mass α := by
  refine (c.exists_drift_le a e).imp fun δ h => ⟨h.1, fun {α Y η} p low y o' near k => (c.exc_sections_le_of_drift_le a y b o o' p (fun z n => ?_) k).trans_eq' ?_⟩
  · grw [c.drift_le a (c.alg_tr _ y) a (c.alg_tr 1 a), h.2 1 (by simpa using h.1) _ (low z), c.tr_one, ← (c.tr z).exc_apply_apply a (c.alg_tr z⁻¹ y)]
    simpa using near z n.ne'
  rw [← excess_reindex (e := .prodPUnit _), reindex_sup]
  congr 2 <;> ext <;> simp [Function.comp_def]

theorem values {A : L.Sub Unit} (a : c.Alg A) (b : Bdl A) (o : On c.σ.sitesᶜ A) (e : 0 < ε) :
    ∃ δ > 0, ∀ α, Thin δ 1 α → ∀ k, exc (sec c.σ k A) (c.K k α ⊔ A.pow _) ≤ ε * mass α := by
  obtain ⟨δ, d, h⟩ := values_of_low a b o (half_pos e)
  obtain ⟨r, p, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (Metric.tendsto_nhds.1 ((c.continuous_tr A).tendsto 1) _ (half_pos e))
  exact ⟨_, lt_min d p, fun α t => add_halves ε ▸ h t.1 (t.mono (by simp)).2 a o fun z n =>
    (excess_le_dist₂ ..).trans (by simpa using (near ((t.mono (min_le_right ..)).3 n)).le)⟩

theorem isProfile_indicator {U : Set Z} (m : MeasurableSet U) (b : Bornology.IsBounded U) (e : 0 < ε) : IsProfile (U.indicator fun _ => ε) :=
  ⟨Set.indicator_nonneg fun _ _ => e.le, (MeasureTheory.integrableOn_const b.measure_lt_top.ne).integrable_indicator m,
    .of_support_subset_isCompact b.isCompact_closure (Set.support_indicator_subset.trans subset_closure)⟩

theorem excess_pack (f : Frame c) {A : L.Sub Unit} {Q} (q : On f.Sᶜ Q) (o : On f.sitesᶜ A) (α) :
    f.k * exc (pack f.Φ Q) (f.K α ⊔ A) = exc Q (c.K f.k α ⊔ A.pow _) := by
  have i := f.indep (f.off (c.on_K f.k α)); have a := On.mono o f.sub_S; have j : Indep (A.pow (Fin f.k)) _ := f.indep (Class.pow _ a)
  nth_rw 1 [show A = pack f.Φ (A.pow _) by simp [f.packing.packs.pack_pow (f.indep a).symm]]
  rw [Frame.K, ← f.packing.packs.pack_sup i.base j.base, f.packing.excess_pack_eq_div_card (f.indep q) (i.sup_left j), Nat.card_fin, mul_div_cancel₀ _ f.pos.ne']

theorem enough {A : L.Sub Unit} (a : c.Alg A) (b : Bdl A) (o : On c.σ.sitesᶜ A) (e : 0 < ε) {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ k in atTop, ∀ (x : c.Valued Ω) N, On c.σ.sites N → (rk A - ε) * corank N - δ ≤ exc (x (sec c.σ k A)) N := by
  filter_upwards [Fibres.enough (σ := c.σ) ⟨c.reg_of_alg a, b, o⟩ (lt_min e d)] with k h x N n
  refine le_trans ?_ ((h x _ N o n).trans_eq ?_)
  · gcongr; exacts [Fibres.corank_nonneg _, min_le_left .., min_le_right ..]
  · rw [sec, x.map_reindex _ (x.le (c.σ.const_Γ ..)), ← excess_reindex (e := .prodPUnit _)]; congr 1; ext; simp [Function.comp_def]

def translate (x : c.Valued Ω) (u : Z) : c.Valued Ω :=
  x.comp (.ofPEmb (c.tr u) x.le fun _ _ _ => c.tr_perm ..) (fun _ _ _ (h : c.C _) => by simpa [h] using h) fun _ _ _ => c.alg_tr u

@[simp] theorem translate_apply (x : c.Valued Ω) (u) : translate x u X = x (c.tr u X) := rfl

variable {x : c.Valued Ω} (free : ∀ u ∈ c.periods x, Z.pos u = 0)
include free

theorem tendsto_excess₂ (a : c.Alg X) (a' : c.Alg X') : Tendsto (fun u => exc (translate x u X) (translate x u X')) (far Z) (𝓝 (exc X X')) := by
  refine tendsto_order.2 ⟨fun r l => ?_, fun r l => .of_forall fun u => ((translate x u).exc_point_le₂ a a').trans_lt l⟩
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt (sub_pos.2 l) 8
  obtain ⟨A, (b : c.Expr A), d⟩ := Metric.mem_closure_iff.1 a ε e; obtain ⟨B, (b' : c.Expr B), d'⟩ := Metric.mem_closure_iff.1 a' ε e
  obtain ⟨g, o, o'⟩ := exists_off c.σ.countable A B
  have p := Constants.expr_perm g b; have p' := Constants.expr_perm g b'
  obtain ⟨M, few⟩ := Moduli.Regular.card_jumps c (c.alg_of_expr p) (c.isBundle_of_expr p) o (c.alg_of_expr p') (c.isBundle_of_expr p') o' e one_pos
  by_contra! h
  obtain ⟨z, bad, apart⟩ := exists_spread h
  obtain ⟨n, big⟩ := exists_nat_gt M
  rw [← Fintype.card_fin n] at big
  refine big.not_ge (few x (fun i : Fin n => z i) (fun i j n s t a b m => apart (Fin.val_injective.ne n) s t a b (free _ m)) fun i => ?_)
  have h := abs_excess_sub_le₄ (translate x (z i) X) (translate x (z i) X') (translate x (z i) A) (translate x (z i) B)
  grw [GaussianFoundations.PPoint.dist_le _ a (c.alg_of_expr b), GaussianFoundations.PPoint.dist_le _ a' (c.alg_of_expr b')] at h
  rw [← translate_apply, ← translate_apply, GaussianFoundations.PPoint.map_perm _ _ (c.alg_of_expr b), GaussianFoundations.PPoint.map_perm _ _ (c.alg_of_expr b'),
    Emb.excess_hom_eq, Emb.excess_hom_eq]
  linarith [abs_le.1 h, abs_le.1 (abs_excess_sub_le₄ X X' A B), bad i]

theorem fills (a : c.Alg X) (b : Bdl X) (o : On c.σ.sitesᶜ X) (y : On c.σ.sitesᶜ Y) {k : ℕ} (pos : 0 < k) : ∀ᶠ u in far Z, ∀ N : Ω.Sub (Fin k),
    On c.σ.sites N → corank N * exc (translate x u X) Y ≤ exc (x (c.σ.Γ k (sheaf X))) (N.left ι ⊔ Y.right _) + ht X + 1 := by
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt one_pos (2 * k : ℝ)
  obtain ⟨δ, d, thin⟩ := Moduli.Regular.thin_layer c a b o e
  obtain ⟨α, ⟨n, whole⟩, t⟩ := ((c.square.frequently_thin (Nat.cast_pos.2 pos)).and_eventually (c.square.eventually_diagonal d)).exists
  have size := c.σ.le_rk_Γ (k := k) (c.σ.dom_sheaf (c.reg_of_alg a) o)
  rw [sat_sheaf b, height_sheaf b] at size
  have p (j : ℕ) : IsProfile ((j : ℝ) • α) := t.thin.1.smul j.cast_nonneg
  have const := c.σ.const_Γ k (sheaf X)
  set Γ := c.σ.Γ k (sheaf X)
  obtain ⟨K, alg, on, top, anti, rank, near⟩ : ∃ K : ℕ → L.Sub (Fin k), (∀ j, c.Alg (K j)) ∧ (∀ j, On c.σ.sites (K j)) ∧ K 0 = ⊤ ∧ (∀ j, K (j + 1) ≤ K j) ∧
      K n = ⊥ ∧ ∀ j, exc (Γ ⊓ (K j).left ι) ((K (j + 1)).left ι ⊔ X.right _) ≤ ε * mass α :=
    ⟨fun j => c.K k ((j : ℝ) • α), by simp, by simp, by simp, fun j => c.K_anti (p _) (p _) (smul_le_smul_of_nonneg_right (by simp) t.thin.1.1) k,
      by rw [← rk_eq_zero, c.rk_K (p n), ← mass, mass_smul]; simp [whole], fun j => by simpa [add_smul] using thin k t.thin (p j)⟩
  have g j : c.Alg (Γ ⊓ (K j).left ι) := Class.inf _ (x.le const) (Class.left _ (alg j))
  have all j : ∀ᶠ u in far Z, ∀ N : Ω.Sub (Fin k), On c.σ.sites N → corank (N ⊔ translate x u (K j)) * exc (translate x u X) Y + exc Γ ((K j).left ι) ≤
      exc (x Γ) ((N ⊔ translate x u (K j)).left ι ⊔ Y.right _) + 2 * ε * (j * mass α) + corank (K j) * rk X := by
    induction j with
    | zero => simp [top, corank, excess_eq_zero₂.2 le_top]
    | succ j h =>
      filter_upwards [h, (tendsto_excess₂ free (g j) (Class.left _ (alg (j + 1)))).eventually_const_le (sub_lt_self _ (mul_pos e t.mass_pos))] with u h lim N oN
      specialize h N oN
      have fix : translate x u Γ = x Γ := by simp [const]
      rw [← fix] at h ⊢
      generalize translate x u = x at *
      have l := x.mono (alg _) (alg _) (anti j)
      have sub := x.inf_le (x.le const) (Class.left _ (κ := ι) (alg j))
      rw [x.map_left (alg _)] at lim sub
      have one := layer (sub.trans inf_le_right) l (x.on (alg _) (on _)) (x.on (alg _) (on _)) oN (x.on a o) y
      grw [← x.map_left_sup_right (alg _) a (On.indep_compl (on _) o), x.exc_point_le₂ (g j) (by in_class), near, excess_of_ge₂ l, x.rk_eq (alg _), x.rk_eq (alg _),
        x.rk_eq a] at one
      have le : (N ⊔ x (K (j + 1))).left ι ⊔ Y.right _ ≤ (N ⊔ x (K j)).left ι ⊔ Y.right _ := by gcongr
      have two := excess_mono₃ (sub.trans (inf_le_inf_left _ (le_sup_of_le_left (b := Y.right _) (left_mono (le_sup_right (a := N))))))
        (le_refl ((N ⊔ x (K (j + 1))).left ι ⊔ Y.right _))
      rw [excess_eq_rank_sub_rank_inf₂ (_ ⊓ _), inf_assoc, inf_eq_right.2 le] at two
      rw [excess_eq_rank_sub_rank_inf₂ (_ ⊓ _), inf_assoc, ← left_inf, inf_eq_right.2 (anti j)] at lim
      rw [exc, sup_left_comm, sup_eq_left.2 l] at one
      rw [excess_eq_rank_sub_rank_inf₂ Γ, excess_eq_rank_sub_rank_inf₂ (x Γ), corank, corank] at h ⊢
      push_cast; linarith
  filter_upwards [all n] with u h N oN
  specialize h N oN
  simp only [rank, GaussianFoundations.PPoint.map_bot, sup_bot_eq, left_bot, excess_bot₂, whole] at h
  rw [show corank (⊥ : L.Sub (Fin k)) = k by simp [corank]] at h
  linarith

end Maass.Legs.Frozen

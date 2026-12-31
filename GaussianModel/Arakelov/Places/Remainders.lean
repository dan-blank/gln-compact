import GaussianModel.Arakelov.Places.NormDescent
import GaussianModel.MaassForms.Reduction.ValuationRanks.TensorElementaryDivisors

noncomputable section
namespace Arakelov.Places
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology GaussianVarieties GaussianVarieties.Pascal Function RankTwoForms.Planes Real Setting Ground
open GaussianFoundations.Motives (GalQ)
open GaussianFoundations.Laurent (Op range_graph_iff graph_ofFEmb)
variable [Ground] {α : Type} [Finite α] {ε b t : ℝ} {S : Set Site}

theorem graph_remainder {M : Width τ} [M.Linear] (𝔉 : Frame matrices M) (x : Qbar) {n} (r : M.Ratio n t) :
    (𝔉.act fun i => matrixOf (M i) (remainder x (n i))).graph = idem (step 𝔉.toActs (none, t)) (step 𝔉.toActs (x, t)) := by
  have ker o := step_eq_check 𝔉 o r
  have := 𝔉.act_add (ker none).1 (ker (some 0)).1
  conv_lhs at this => simp only [check, Option.elim, matrixOf_one_sub, sub_add_cancel, RankTwoForms.Planes.Acts.act_one]
  rw [(ker _).2, (ker _).2, ← sub_eq_of_eq_add this]
  exact graph_eq_idem ((𝔉.act_mul (ker _).1 (ker x).1).symm.trans (congrArg _ (funext fun _ => remainder_mul ..)))
    ((𝔉.act_mul (ker x).1 (ker _).1).symm.trans (congrArg _ (funext fun _ => remainder_mul ..)))

theorem exists_maps (m : α → Qbar × ℝ) (pb : 0 < b) (pos : 0 < ε) (big : ¬S.Countable) :
    ∃ y : α → L.Map Unit Unit, (∀ a, OverNumbers (y a).graph ∧ On S (y a).graph) ∧
      ∀ (t : ℝ) {M : Width τ} [M.Linear] (𝔉 : Frame matrices M), M.scale = b * exp t → 𝔉.sites ⊆ S → ∃ u : (L.Map Unit Unit)ˣ, On S u.1.graph ∧ IsNearBoundedHeight 0 (ε * exp t) u.1.graph ∧
        ∀ (σ : GalQ) a n, M.Ratio n (m a).2 →
          dist (u * (𝔉.act fun i => matrixOf (M i) (remainder (σ (m a).1) (n i))) * u⁻¹.1).graph (translate matrices t σ (y a).graph) ≤ ε := by
  obtain ⟨A, num, h⟩ := exists_translates (fun p : α × Bool => (cond p.2 (some (m p.1).1) none, (m p.1).2)) pb (show 0 < ε / 8 by positivity)
  let R a := idem (A (a, false)) (A (a, true))
  have near {u : (L.Map Unit Unit)ˣ} {p : L.Map Unit Unit} {X Y X' Y'} (e : p.graph = idem X Y) (x : dist (u.1.image X) X' ≤ ε / 8) (y : dist (u.1.image Y) Y' ≤ ε / 8) :
      dist (u * p * u⁻¹.1).graph (idem X' Y') ≤ ε / 4 := by
    have bij := Lin.Map.isUnit_iff.1 u.isUnit
    rw [show (u * p * u⁻¹.1).graph = idem (u.1.image X) (u.1.image Y) from rel_ext <| bij.2.forall₂.2 fun x y => by
      simpa [show u⁻¹.1 (u.1 x) = x from DFunLike.congr_fun u.inv_mul x, bij.1.eq_iff, -_root_.map_sub, ← _root_.map_sub u.1] using congrArg (·.Rel x y) e]
    grw [idem, idem, dist_inf_inf, dist_comap_le, dist_comap_le]; linarith
  have key a : ∃ y : L.Map Unit Unit, OverNumbers y.graph ∧ dist (R a) y.graph ≤ 3 * ε / 4 := by
    let H := {σ | ∀ k, translate matrices 0 σ (A k) = A k}
    have mem k : numberField H (A k) := ⟨(num k).field, fun _ m => m k⟩
    obtain ⟨y, k, e⟩ := (rich (constants_le_numberField H)).exists_map_near_rel (R := R a) (Class.inf _ (Class.comap _ (mem _)) (Class.comap _ (mem _)))
    obtain ⟨u, i, -, -, d⟩ := h 0 ((levels matrices).frame b) (by simp [Levels.scale_width _ pb])
    obtain ⟨u, rfl⟩ := Lin.Map.isUnit_iff.2 i
    have g := graph_remainder ((levels matrices).frame b) (m a).1 (Width.ratio_len _ (clamp_mem (m a).2).1)
    rw [step_clamp_eq_step, step_clamp_eq_step] at g
    replace d := near g (d (1, a, false)) (d (1, a, true))
    simp only [translate_zero (num _).field] at d
    have p := (excess_map_le₃ .fst ..).trans ((excess_le_dist₂ ..).trans d); have q := abs_le.1 ((abs_rk_sub_le ..).trans d)
    rw [Lin.Map.graph_total] at p; rw [Lin.Map.rk_graph] at q
    exact ⟨y, ⟨k.1, (eventually_all.2 fun k => (num k).fixed).mono k.2⟩, by rw [dist_comm, dist_eq_two_mul_excess, y.rk_graph]; linarith⟩
  choose y mem close using key
  obtain ⟨T, -, c, o⟩ := On.exists_countable_family (S := .univ) (X := fun k : α × Bool => (A k).prod (y k.1).graph) fun _ => let ⟨S, c, f⟩ := Sited.exists_fixed _; ⟨S, le_top, c, f⟩
  replace o k := Maass.Reduction.ValuationRanks.Valuations.mem_prod_iff.1 (o k)
  obtain ⟨g, sub⟩ : ∃ g : Equiv.Perm Site, g '' T ⊆ S := by
    have := c.to_subtype; have : Infinite S := Set.Infinite.to_subtype (big ·.countable)
    obtain ⟨e⟩ : Nonempty (T ↪ S) := (nonempty_embedding_nat T).map (·.trans (Infinite.natEmbedding _))
    obtain ⟨g, h⟩ := Site.exists_perm (u := fun s : T => s) (v := fun s => e s) (by simp [Subtype.val_inj])
    exact ⟨g, Set.image_subset_iff.2 fun s m => Set.mem_preimage.2 (h ⟨s, m⟩ ▸ (e _).2)⟩
  refine ⟨fun a => (perm g).onMap (y a), fun a => ?_, fun t M _ 𝔉 scale le => ?_⟩ <;> simp only [← Hom.map_graph]
  · exact ⟨⟨SubField.perm_mem _ g (mem a).field, (mem a).fixed.mono fun σ e => by rw [PartialFieldEmb.map_perm _ g (mem a).field, e]⟩, On.mono (On.image (o (a, true)).2 g) sub⟩
  have := (h t (𝔉.move g⁻¹) scale).move g
  simp only [step_move, perm_perm_inv] at this
  obtain ⟨u, lies, i, bdl, height, d⟩ := this.exists_on' big ⟨_, Set.union_subset le sub, 𝔉.finite.countable.union (c.image _),
    Sum.forall.2 ⟨fun _ => On.inl (on_step ..), fun a => On.inr (On.image ((translate matrices t a.1).on (num _).field (o _).1) g)⟩⟩
  obtain ⟨u, rfl⟩ := Lin.Map.isUnit_iff.2 i
  refine ⟨u, lies, smallHeight_zero_iff.2 ⟨bdl, height.trans (by gcongr; linarith)⟩, fun σ a n r => ?_⟩
  have k := fun k => (num k).field
  specialize close a
  rw [← (translate matrices t σ).dist_eq (by simp [R, idem, Class.inf, Class.comap, k]) (mem a).field, ← (perm g).dist_eq] at close
  exact ((dist_triangle ..).trans (add_le_add (near (graph_remainder 𝔉 _ r) (d (σ, a, false)) (d (σ, a, true))) (close.trans_eq' (by rw [PartialFieldEmb.map_perm _ g (mem a).field]; simp [R, idem, Class.comap, k])))).trans_eq (by ring)

end Arakelov.Places

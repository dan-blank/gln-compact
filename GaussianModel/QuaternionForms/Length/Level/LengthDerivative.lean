import GaussianModel.QuaternionForms.Length.Level.FiniteModules

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Function MulOpposite Filter Topology Submodule Levels
open scoped ENNReal Pointwise

variable {E M N ι : Type} [VField E] [AddCommGroup M] [Module (𝒪 E)ᵐᵒᵖ M] [AddCommGroup N] [Module (𝒪 E)ᵐᵒᵖ N]
  {X X' Y Y' Z : Submodule (𝒪 E)ᵐᵒᵖ M} {x : M} {a b c e : 𝒪 E} {s t : ℝ} {α : Type*} (f : M →ₗ[(𝒪 E)ᵐᵒᵖ] N)

namespace Levels

theorem lev_le_share (l : Z ≤ X) (s : ℝ) : lev s Z Y ≤ .ofReal s * share X Y := by
  obtain p | p := le_or_gt s 0
  · simp [lev_of_nonpos p]
  · exact (ENNReal.div_le_iff' (by simpa) (by simp)).1 (le_iSup₂_of_le Z l (le_iSup₂_of_le s p le_rfl))

theorem share_le {r} (h : ∀ Z ≤ X, Z.FG → ∀ s, 0 < s → lev s Z Y ≤ .ofReal s * r) : share X Y ≤ r :=
  iSup₂_le fun _ l => iSup₂_le fun s p => ENNReal.div_le_of_le_mul' (lev_le_of_fg fun Z k g => h Z (k.trans l) g s p)

theorem le_share {r} (p : 0 < s) (h : .ofReal s * r ≤ lev s X Y) : r ≤ share X Y :=
  (ENNReal.mul_le_mul_iff_right (by simpa) (by simp)).1 (h.trans (lev_le_share le_rfl s))

end Levels

@[gcongr] theorem share_mono (h : X ≤ X') (k : Y' ≤ Y) : share X Y ≤ share X' Y' :=
  share_le fun _ l _ s _ => (lev_anti k).trans (lev_le_share (l.trans h) s)

theorem share_eq_zero (h : Len X Y = 0) : share X Y = 0 := le_zero_iff.1 <| share_le fun _ l _ _ _ => by grw [lev_le_Len, l, h, mul_zero]

theorem share_triangle (X Y Z : Submodule (𝒪 E)ᵐᵒᵖ M) : share X Z ≤ share X Y + share Y Z := share_le fun W l _ s _ => by
  grw [mul_add, ← lev_le_share l, ← lev_le_share (inf_le_left (b := W)), lev, Len.triangle W ((mulϖ s W ⊔ Y) ⊓ W), Len.inf_self]
  refine add_le_add le_rfl ?_
  rw [sup_inf_assoc_of_le _ (mulϖ_le ..), Len.sup_left, Len.eq_zero le_sup_left, zero_add, sup_left_idem, lev]; gcongr; exact inf_le_right

@[simp] theorem share_sup_self : share (X ⊔ Y) Y = share X Y := by
  refine le_antisymm (share_le fun Z l _ s _ => le_of_eq_of_le ?_ (lev_le_share (inf_le_left (b := Z ⊔ Y)) s)) (share_mono le_sup_left le_rfl)
  rw [← lev_sup_self (X := X ⊓ _), sup_comm (X ⊓ _), ← sup_inf_assoc_of_le _ le_sup_right, inf_eq_right.2 (sup_le (sup_comm X Y ▸ l) le_sup_left), lev_sup_self]

theorem share_map_left (X : Submodule (𝒪 E)ᵐᵒᵖ M) (Y) : share (X.map f) Y = share X (Y.comap f) := by
  refine le_antisymm (share_le fun Z l _ s _ => ?_) (share_le fun Z l _ s _ => lev_map f Y ▸ lev_le_share (Submodule.map_mono l) s)
  rw [← inf_eq_right.2 l, map_inf_eq_map_inf_comap, lev_map]; exact lev_le_share inf_le_left s

@[simp] theorem share_self_inf : share X (X ⊓ Y) = share X Y := by
  have h Y : share X Y = share ⊤ (Y.comap X.subtype) := by rw [← share_map_left, map_subtype_top]
  simp [h]

theorem share_map_le : share (X.map f) (Y.map f) ≤ share X Y := by rw [share_map_left]; exact share_mono le_rfl (Submodule.le_comap_map ..)

theorem share_comap_le (X Y : Submodule (𝒪 E)ᵐᵒᵖ N) : share (X.comap f) (Y.comap f) ≤ share X Y := by
  rw [← share_map_left]; exact share_mono (Submodule.map_comap_le ..) le_rfl

theorem share_sup_le : share (X ⊔ X') Y ≤ share X Y + share X' Y := by
  refine (share_triangle _ (X' ⊔ Y) _).trans (add_le_add ?_ share_sup_self.le)
  exact (share_mono (sup_le_sup_left le_sup_left X) le_rfl).trans (share_sup_self.trans_le (share_mono le_rfl le_sup_right))

theorem share_iSup {X : α → Submodule (𝒪 E)ᵐᵒᵖ M} (d : Directed (· ≤ ·) X) : share (⨆ i, X i) Y = ⨆ i, share (X i) Y := by
  cases isEmpty_or_nonempty α
  · simp [iSup_of_empty, share_eq_zero]
  refine le_antisymm (share_le fun Z l g s _ => ?_) (iSup_le fun i => share_mono (le_iSup X i) le_rfl)
  obtain ⟨S, h⟩ := ((fg_iff_compact Z).1 g).exists_finset_of_le_iSup X l
  obtain ⟨i, k⟩ := d.finset_le S
  grw [← le_iSup _ i]; exact lev_le_share (h.trans (iSup₂_le k)) s

theorem Saturated.share_eq (h : Saturated Y) : share X Y = Rk X Y :=
  le_antisymm (share_le fun Z l g s _ => by grw [lev, h.Len_level g, l])
    (Rk.le_of_fg fun Z l g => by simpa [lev, h.Len_level g] using lev_le_share (Y := Y) l 1)

theorem Rk_le_share : Rk X Y ≤ share X Y := by
  rw [← Rk.closure_right, ← Saturated.share_eq (Rk.closed_closure Y)]; exact share_mono le_rfl (Rk.le_closure Y)

theorem Levels.share_top_le [IsLat (𝒪 E) M] : share X Y ≤ Rk (⊤ : Submodule (𝒪 E)ᵐᵒᵖ M) ⊥ := (share_mono le_top bot_le).trans_eq saturated_bot.share_eq
theorem share_ne_top (g : X.FG) : share X Y ≠ ∞ := by
  obtain ⟨n, f, rfl⟩ := exists_onto g
  rw [share_map_left]; exact ne_top_of_le_ne_top (by simp) share_top_le

@[simp, aesop (rule_sets := [finiteness]) safe apply] theorem share_ne_top' [Module.Finite (𝒪 E)ᵐᵒᵖ (M ⧸ Y)] : share X Y ≠ ∞ := by
  have := share_map_left Y.mkQ X ⊥
  rw [Submodule.comap_bot, ker_mkQ] at this
  exact this ▸ ne_top_of_le_ne_top (share_ne_top Module.Finite.fg_top) (share_mono le_top le_rfl)

theorem Len_le_add_share (s : ℝ) : Len X Y ≤ .ofReal s * share X Y + Len (mulϖ s X) Y :=
  (Len.triangle _ (mulϖ s X ⊔ Y) _).trans (add_le_add (lev_le_share le_rfl s) (Len.sup_self ..).le)

theorem Len_le_mul_share (h : mulϖ s X ≤ Y) : Len X Y ≤ .ofReal s * share X Y := by grw [Len_le_add_share s, Len.eq_zero h, add_zero]

theorem tendsto_share_mulϖ (s : ℝ) : Tendsto (fun t => share (mulϖ t X) Y) (𝓝[≥] s) (𝓝 (share (mulϖ s X) Y)) := by
  have a : Antitone (mulϖ · X) := fun _ _ l => mulϖ_mono l le_rfl
  refine continuousWithinAt_Ioi_iff_Ici.1 (le_of_le_of_eq (Antitone.tendsto_nhdsGT (fun _ _ l => share_mono (a l) (le_refl Y)) s) (congrArg _ ?_))
  rw [sSup_image', ← share_iSup (X := fun t : Set.Ioi s => mulϖ t X) (a.comp_monotone (Subtype.mono_coe _)).directed_le]
  refine le_antisymm (share_mono (iSup_le fun t => a (le_of_lt t.2)) le_rfl) ((share_triangle _ _ _).trans_eq ((congrArg (· + _) ?_).trans (zero_add _)))
  exact share_eq_zero (Len_mulϖ_eq_zero fun t l => le_iSup_of_le ⟨t, l⟩ le_rfl)

namespace Levels

theorem Len_twice (p : 0 ≤ s) (q : 0 ≤ t) : Len Z (mulϖ t (mulϖ s X) ⊔ Y) = Len Z (mulϖ (s + t) X ⊔ Y) := by
  rw [add_comm]
  refine le_antisymm ?_ (by grw [mulϖ_mulϖ_le])
  grw [Len.triangle Z (mulϖ (t + s) X ⊔ Y) (mulϖ t _ ⊔ Y), Len.sup_sup, Len_mulϖ_mulϖ q p]; simp

theorem lev_add (p : 0 ≤ s) (q : 0 ≤ t) : lev (s + t) X Y = lev t (mulϖ s X) Y + lev s X Y := by
  have := Len.sup_left (mulϖ s X) X (mulϖ (s + t) X ⊔ Y)
  rw [sup_eq_right.2 (mulϖ_le s X), ← sup_assoc, sup_of_le_left (a := mulϖ s X) (mulϖ_mono (le_add_of_nonneg_right (a := s) q) (le_refl X))] at this
  rwa [lev, lev, Len_twice p q]

theorem lev_le_mulϖ (g : X.FG) (l : Z ≤ mulϖ s X) : lev t Z Y ≤ lev t (mulϖ s X) Y := lev_le_of_fg fun W k h => by
  replace k := k.trans l
  rw [← mulϖ_max] at k ⊢
  have p := le_max_right s 0
  generalize max s 0 = s at *
  have := (tendsto_Len_near g (l := 𝓝[>] s) tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)).const_add (lev t (mulϖ s X) Y)
  refine ge_of_tendsto (by simpa using this) (eventually_nhdsWithin_of_forall (s := Set.Ioi s) (a := s) fun u l => ?_)
  obtain ⟨V, g, a, b⟩ := exists_fg_between (exists_near E p l).choose_spec g
  refine (Len_level_mono (g.sup h) (le_sup_of_le_left le_sup_right) t).trans ((Len.mono_left (sup_le b k)).trans ?_)
  refine (Len.triangle _ (mulϖ t (mulϖ s X) ⊔ Y) _).trans (add_le_add le_rfl ?_)
  grw [Len.sup_sup, Len_mulϖ_le, Len.self, add_zero]; exact Len.anti_right (le_sup_of_le_left a)

theorem concaveOn_lev (g : X.FG) : ConcaveOn ℝ (.Ici 0) fun s => (lev s X Y).toReal := by
  obtain ⟨n, ι, _, a, e⟩ := exists_lenTo g Y
  have l s i : (lev s X Y).toReal ≤ n * lenTo s (a i) := e s ▸ ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => mul_nonneg n.cast_nonneg (lenTo_nonneg ..)⟩ i
  refine ⟨convex_Ici 0, fun s p t q u w hu hw h => (le_ciInf fun i => ?_).trans (e _).ge⟩
  exact le_trans (add_le_add (smul_le_smul_of_nonneg_left (l s i) hu) (smul_le_smul_of_nonneg_left (l t i) hw))
    (((concaveOn_lenTo (a i)).smul n.cast_nonneg).2 p q hu hw h)

theorem lev_div (g : X.FG) (p : 0 ≤ s) (q : 0 < t) : (lev t (mulϖ s X) Y / .ofReal t).toReal = slope (fun s => (lev s X Y).toReal) s (s + t) := by
  rw [slope_def_field, ← Gauge.toReal_of_add (lev_add p q.le).symm (lev_ne_top g)]; simp [q.le]

theorem share_mulϖ_ne_top (g : X.FG) : share (mulϖ s X) Y ≠ ∞ := ne_top_of_le_ne_top (share_ne_top g) (share_mono (mulϖ_le ..) le_rfl)

theorem tendsto_lev_mulϖ (g : X.FG) (p : 0 ≤ s) : Tendsto (fun t => lev t (mulϖ s X) Y / .ofReal t) (𝓝[>] 0) (𝓝 (share (mulϖ s X) Y)) := by
  have u t : lev t (mulϖ s X) Y / .ofReal t ≤ share (mulϖ s X) Y := ENNReal.div_le_of_le_mul' (lev_le_share le_rfl t)
  have n t := ne_top_of_le_ne_top (share_mulϖ_ne_top g) (u t)
  refine tendsto_order.2 ⟨fun r h => ?_, fun r h => .of_forall fun t => (u t).trans_lt h⟩
  simp only [share, lt_iSup_iff] at h
  obtain ⟨Z, l, t, q, h⟩ := h
  filter_upwards [Ioo_mem_nhdsGT q] with u ⟨a, b⟩
  refine h.trans_le ((ENNReal.div_le_div_right (lev_le_mulϖ g l) _).trans ?_)
  rw [← ENNReal.toReal_le_toReal (n _) (n _), lev_div g p q, lev_div g p a]
  exact (concaveOn_lev g).slope_anti p ⟨add_nonneg p a.le, by simp [a.ne']⟩ ⟨add_nonneg p q.le, by simp [q.ne']⟩ (by linarith)

theorem tendsto_lev (g : X.FG) : Tendsto (fun t => lev t X Y / .ofReal t) (𝓝[>] 0) (𝓝 (share X Y)) := by simpa using tendsto_lev_mulϖ (Y := Y) g le_rfl

end Levels

theorem Levels.share_eq_iSup (s : ℝ) : share (mulϖ s X) Y = ⨆ Z : {Z // Z ≤ X ∧ Z.FG}, share (mulϖ s Z.1) Y := by
  refine le_antisymm (share_le fun W l g t _ => ?_) (iSup_le fun Z => by grw [Z.2.1])
  obtain ⟨Z, l, g, k⟩ := exists_fg_le_mulϖ g l
  grw [← le_iSup _ ⟨Z, l, g⟩]; exact lev_le_share k t

theorem share_prod (X' Y' : Submodule (𝒪 E)ᵐᵒᵖ N) : share (X.prod X') (Y.prod Y') = share X Y + share X' Y' := by
  refine le_antisymm (by grw [LinearMap.prod_eq_sup_map X, share_sup_le, share_map_left, share_map_left, prod_comap_inl, prod_comap_inr]) ?_
  conv_lhs => rw [← mulϖ_zero (X := X), ← mulϖ_zero (X := X'), share_eq_iSup, share_eq_iSup]
  refine ENNReal.iSup_add_iSup_le fun ⟨Z, l, g⟩ ⟨Z', l', g'⟩ => ?_
  simp only [mulϖ_zero]
  refine le_of_tendsto' ((tendsto_lev g).add (tendsto_lev g')) fun t => ?_
  refine ENNReal.add_div.ge.trans (ENNReal.div_le_of_le_mul' (le_of_eq_of_le ?_ (lev_le_share (Submodule.prod_mono l l') t)))
  rw [lev, lev, lev, ← Len.prod, ← prod_sup_prod]; simp only [LinearMap.prod_eq_sup_map, mulϖ_sup, map_mulϖ]

theorem Saturated.share_mulϖ_eq (h : Saturated (⊥ : Submodule (𝒪 E)ᵐᵒᵖ M)) (s : ℝ) : share (mulϖ s X) (mulϖ s Y) = share X Y := by
  obtain p | p := le_total s 0
  · simp [mulϖ_of_nonpos p]
  have e {Z t} (q : 0 < t) : lev t (mulϖ s Z) (mulϖ s Y) = lev t Z Y := by
    rw [lev, lev, Len_twice p q.le, add_comm, ← Len_twice q.le p, ← mulϖ_sup, h.Len_mulϖ_eq]
  refine le_antisymm (share_le fun W l g t q => ?_) (share_le fun Z l _ t q => e q ▸ lev_le_share (mulϖ_mono le_rfl l) t)
  obtain ⟨Z, l, g, k⟩ := exists_fg_le_mulϖ g l
  grw [lev_le_mulϖ g k, e q, lev_le_share l]

theorem share_mulϖ_img (p : 0 ≤ s) (a : 𝒪 E) : share (mulϖ s ⊤) (img a) = .ofReal (1 - rks s (a : E)) := by
  have e {t} (q : 0 < t) : lev t (mulϖ s ⊤) (img a) = .ofReal (lenTo (s + t) (a : E) - lenTo s (a : E)) := by
    rw [ENNReal.ofReal_sub _ (lenTo_nonneg ..), ← lev_img, lev_add p q.le, lev_img, ENNReal.add_sub_cancel_right (by simp)]
  refine le_antisymm (share_le fun Z l _ t q => ?_) (le_of_tendsto (x := 𝓝[>] s)
    (ENNReal.tendsto_ofReal (((tendsto_rks_right s (a : E)).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)).const_sub 1)) ?_)
  · grw [lev_le_mulϖ Module.Finite.fg_top l, e q, lenTo_sub_le p (by linarith), add_sub_cancel_left, ENNReal.ofReal_mul q.le]
  · filter_upwards [self_mem_nhdsWithin] with t l
    have q : 0 < t - s := sub_pos.2 l
    exact le_share q (by grw [e q, ← ENNReal.ofReal_mul q.le, add_sub_cancel, le_lenTo_sub p (le_of_lt l)])

@[simp] theorem share_top_img (a : 𝒪 E) : share ⊤ (img a) = .ofReal (1 - rks 0 (a : E)) := by simpa using share_mulϖ_img le_rfl a

end QuaternionForms

import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Tiles.Defs
import GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Flanders

noncomputable section

namespace FormsAsCovers.Summit.Far.Tiles

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Submodule MulOpposite Filter Topology
open scoped ENNReal

variable {K F : Type} [OpField K] [OpField F] [Consts K F] {Γ : Grid K F} {t s t' s' n : ℕ}

namespace Free

variable (E : Free Γ)

@[gcongr] theorem mono (a : t ≤ t') (b : s ≤ s') : E.row t s ≤ E.row t' s' := fun _ m => by simpa [a, b] using E.keeps (Γ.one (t' - t) (s' - s)) m

theorem ne_top {Z} (l : Z ≤ E.row t s) (Y) : E.G Z Y ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((E.G.mono l bot_le).trans (E.vol ..).le)

theorem real_row (t s) : E.G.real (E.row t s) ⊥ = t * s * E.u := (congrArg _ (E.vol t s)).trans (ENNReal.toReal_ofReal (by have := E.pos; positivity))

theorem real_eq {Z} (l : Z ≤ E.row t s) (Y) : E.G.real Z Y = E.G.real Z ⊥ - E.G.real (Z ⊓ Y) ⊥ := by
  simp only [eq_sub_iff_add_eq, Gauge.real, ← ENNReal.toReal_add (E.ne_top l _) (E.ne_top (inf_le_left.trans l) _), ← E.G.inf_right, inf_bot_eq]

theorem ofReal_real {Z} (l : Z ≤ E.row t s) (Y) : E.G Z Y = .ofReal (E.G.real Z Y) := (ENNReal.ofReal_toReal (E.ne_top l Y)).symm

theorem gauge_row (a : t ≤ t') (b : s ≤ s') : E.G (E.row t' s') (E.row t s) = .ofReal ((t' * s' - t * s) * E.u) := by
  rw [E.ofReal_real le_rfl, E.real_eq le_rfl, inf_of_le_right (E.mono a b), E.real_row, E.real_row, sub_mul]

theorem full (t s) : IsFull K E.φ ∅ (E.row t s) := fun c _ _ m => by
  simpa using E.keeps (show 1 * emb K F c ∈ _ from (Γ.sec 0 0).smul_mem (op c) (Γ.one ..)) m

variable [Serves K F] {A : E.Sub} {τ : F}

theorem ker_le (τ : F) (t s) : E.G.real (E.row t s ⊓ (E.φ τ).ker) ⊥ ≤ t * s * E.u * (1 - ‖τ‖) := E.real_row t s ▸ (E.full t s).ker_le (E.ne_top le_rfl _) τ

theorem leading_le (l : A ≤ E.row (t + 1) s ⊓ (E.φ τ).ker) : E.G.real A (E.row t s) ≤ s * E.u * (1 - ‖τ‖) := by
  have shift (j : ℕ) : ∃ B ≤ E.row (t + j + 1) s ⊓ (E.φ τ).ker, E.G A (E.row t s) ≤ E.G B (E.row (t + j) s) := by
    induction j with
    | zero => exact ⟨A, l, le_rfl⟩
    | succ j h =>
      obtain ⟨B, l, h⟩ := h
      refine ⟨B.map (E.φ Γ.x), ?_, h.trans ?_⟩
      · rintro _ ⟨v, m, rfl⟩
        exact ⟨E.keeps Γ.mem.1 (l m).1, by simpa [LinearMap.mem_ker.1 (l m).2] using congr(E.φ $((Γ.central τ).1.eq) v).symm⟩
      · grw [E.G.map_left, E.G.triangle B (B ⊓ (E.row (t + j + 1) s).comap (E.φ Γ.x)), E.G.self_inf, E.G.mono_left (inf_le_inf_right _ (l.trans inf_le_left)), E.div, add_zero]; rfl
  have sum (j : ℕ) : j * E.G A (E.row t s) ≤ E.G (E.row (t + j) s ⊓ (E.φ τ).ker) ⊥ := by
    induction j with
    | zero => simp
    | succ j h =>
      obtain ⟨B, l, k⟩ := shift j
      rw [Nat.cast_succ, add_one_mul, add_comm, ← E.G.add_of_le (inf_le_inf_right _ (E.mono (by omega : t + j ≤ t + (j + 1)) le_rfl)) bot_le]
      exact add_le_add (k.trans (E.G.mono l inf_le_left)) h
  refine not_lt.1 fun lt => ?_
  obtain ⟨j, big⟩ := exists_lt_nsmul (sub_pos.2 lt) (t * s * E.u * (1 - ‖τ‖))
  have := (ENNReal.toReal_mono (E.ne_top inf_le_left _) (sum j)).trans (E.ker_le ..)
  simp only [nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, Gauge.real, Nat.cast_add] at this big; linarith

end Free

theorem img_mul' (a b : F) : img (a * b) = (img b).map (DistribSMul.toLinearMap Fᵐᵒᵖ F a) := by simp [img, Submodule.map_span]

theorem img_le_of_dvd {a b : F} : a ∣ b → img b ≤ img a := fun ⟨c, e⟩ => (span_singleton_le_iff_mem ..).2 (mem_span_singleton.2 ⟨op c, e.symm⟩)

theorem Rk_img_mul_le (a b : F) : Rk (img a) (img (a * b)) ≤ .ofReal (1 - ‖b‖) := Bezout.Rk_span_le (a := b) (mem_span_singleton_self _)

variable [Serves K F] [Algebra ℚ F] {ε δ r : ℝ}

theorem exists_column (A : Submodule Kᵐᵒᵖ F) (W : RIdeal F) (e : K) (pos : 0 < ε) (small : 0 < δ) : ∃ a ∈ A,
    .ofReal (‖e‖ - ε) ≤ Rk (img (a * emb K F e)) W ∨ ∀ b ∈ A, Rk (img b) (img (a * emb K F e) ⊔ W) ≤ .ofReal δ := by
  obtain ⟨m, big⟩ := exists_pow_lt_of_lt_one (half_pos small) (sub_lt_self 1 pos)
  obtain ⟨η, η0, less⟩ := exists_pos_mul_lt (half_pos small) m
  let f : A →+ F →ₗ[Fᵐᵒᵖ] F ⧸ W := .mk' (fun a => W.mkQ ∘ₗ DistribSMul.toLinearMap Fᵐᵒᵖ F (a * emb K F e)) fun a b => LinearMap.ext (by simp [add_mul])
  obtain ⟨a, max⟩ := Free.exists_greatest (by simp) f (ENNReal.ofReal_pos.2 η0).ne'
  refine ⟨a, a.2, (le_or_gt ..).imp id fun lt => ?_⟩
  simp only [img, Rk_span, iInf_lt_iff] at lt
  obtain ⟨v, ker, lt⟩ := lt
  have large : ε ≤ ‖emb K F e * v‖ := by
    have := (Rk.triangle (img (emb K F e)) (img (emb K F e * v)) ⊥).trans (add_le_add (Rk_img_mul_le ..) le_rfl)
    rw [Rk_img, Rk_img] at this
    replace this : ‖emb K F e‖ ≤ 1 - ‖v‖ + ‖emb K F e * v‖ := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (sub_nonneg.2 (rank_le_one v)) (norm_nonneg _))).1
      (this.trans (ENNReal.ofReal_add (sub_nonneg.2 (rank_le_one v)) (norm_nonneg _)).ge)
    linarith [show 1 - ‖v‖ < _ from (ENNReal.ofReal_lt_ofReal_iff'.1 lt).1, (emb K F).rank_map e]
  have copy (g : 𝔖) (b) (mem : b ∈ A) : Rk (img (b * g • (emb K F e * v))) (img (a * emb K F e) ⊔ W) ≤ .ofReal η := by
    obtain ⟨θ, u, -, swap⟩ := Serves.out (K := K) g ∅ (fun _ => emb K F e * v) Set.countable_empty (by simp)
    refine le_trans ?_ (max ⟨op θ • b, smul_mem _ _ mem⟩)
    rw [← congrArg (img (a * emb K F e) ⊔ ·) W.ker_mkQ, ← Rk.map_map]
    refine Rk.mono ?_ (by rintro _ ⟨z, rfl⟩; exact ⟨_, mem_span_singleton.2 ⟨op z, rfl⟩, rfl⟩)
    grw [img_le_of_dvd (a := b * emb K F θ * emb K F e * v) (by rw [mul_assoc, mul_assoc, show emb K F θ * _ = _ from swap 0, ← mul_assoc b]; exact (u.map _).mul_right_dvd.2 dvd_rfl)]
    exact Submodule.map_le_iff_le_comap.2 ((span_singleton_le_iff_mem ..).2 ⟨v, (Quotient.mk_eq_zero W).2 ker, rfl⟩)
  generalize emb K F e * v = w at *
  have key (n : ℕ) : ∃ I : RIdeal F, ∃ z, I = img z ∧ 1 - ‖z‖ ≤ (1 - ε) ^ n ∧ ∀ b ∈ A, Rk (img (b * z)) (img (a * emb K F e) ⊔ W) ≤ n * .ofReal η := by
    induction n with
    | zero => exact ⟨_, 0, rfl, by simp [img]⟩
    | succ n h =>
      obtain ⟨-, z, -, p, q⟩ := h
      obtain ⟨g, d⟩ := exists_apart_copy w z
      obtain ⟨y, mem, i, j⟩ := Bezout.exists_dvd (I := img z ⊔ img (g • w)) (mem_sup_left (mem_span_singleton_self _)) (mem_sup_right (mem_span_singleton_self _))
      have eq : img y = img z ⊔ img (g • w) := le_antisymm ((span_singleton_le_iff_mem ..).2 mem) (sup_le (img_le_of_dvd i) (img_le_of_dvd j))
      refine ⟨_, y, rfl, ?_, fun b m => by rw [img_mul', eq, Submodule.map_sup, ← img_mul', ← img_mul']; grw [Rk.sup_le_add, q b m, copy g b m]; simp [add_mul]⟩
      have := Rk_img_mul (a := 1) (c := 1) (b := z) (d := g • w) (let ⟨S, p, q⟩ := d.symm; ⟨S, lies_prod.2 ⟨.of_fixed smul_one, p⟩, lies_prod.2 ⟨.of_fixed smul_one, q⟩⟩)
      rw [one_mul, show img (1 : F) = ⊤ from eq_top_iff.2 fun v _ => mem_span_singleton.2 ⟨op v, one_mul v⟩, ← eq] at this
      replace this : Rk.real ⊤ (img y) = Rk.real ⊤ (img z) * Rk.real ⊤ (img (g • w)) := congr(($this).toReal).trans ENNReal.toReal_mul
      simp only [Rk_real_top_img] at this
      exact this.trans_le (mul_le_mul p (show 1 - ‖g • w‖ ≤ _ by rw [rank_smul]; linarith) (sub_nonneg.2 (rank_le_one _)) ((sub_nonneg.2 (rank_le_one _)).trans p))
  obtain ⟨-, z, -, p, q⟩ := key m
  intro b mem
  grw [Rk.triangle _ (img (b * z)), Rk_img_mul_le, q b mem, p, big.le, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul m.cast_nonneg, less.le,
    ← ENNReal.ofReal_add (half_pos small).le (half_pos small).le, add_halves]

variable (Γ) in
def Raises (n : ℕ) (c : F) (κ : ℝ) : Prop := 0 ≤ κ ∧ ∀ (E : Free Γ) (T s), E.G (E.row T s) ((E.row T (s + n)).comap (E.φ c)) ≤ .ofReal κ * .ofReal (s * E.u)

omit [Serves K F] [Algebra ℚ F] in
theorem Raises.add {a b κ μ} (p : Raises Γ n a κ) (q : Raises Γ n b μ) : Raises Γ n (a + b) (κ + μ) := ⟨add_nonneg p.1 q.1, fun E T s => by
  grw [ENNReal.ofReal_add p.1 q.1, add_mul, ← p.2 E T, ← q.2 E T, ← E.G.inf_le_add]
  exact E.G.anti_right fun v m => by simpa using (E.row ..).add_mem m.1 m.2⟩

namespace Free

variable (E : Free Γ) {J : Submodule Kᵐᵒᵖ F} {V : E.Sub} (n0 : 0 < n)
  (dense : ∀ t τ, (∀ a ∈ J ⊓ Γ.sec (t + 1) (n + 1), τ * a = 0) → E.G (V ⊓ E.row t n) (E.φ τ).ker = 0)
include n0 dense

theorem exists_independent (c : F) (e : K) (big : ‖c‖ + ‖e‖ < E.G.real (V ⊓ E.row (t + 1) n) (E.row t n) / (n * E.u)) (pos : 0 < ε) :
    ∃ a ∈ J ⊓ Γ.sec (t + 2) (n + 1), .ofReal (‖e‖ - ε) ≤ Rk (img (a * emb K F e)) (img c) := by
  by_contra none
  have small : Rk (⨆ a : ↥(J ⊓ Γ.sec (t + 2) (n + 1)), img a.1) ⊥ ≤ .ofReal (‖c‖ + ‖e‖) := by
    refine gauge_iSup_le fun s => ENNReal.le_of_forall_pos_le_add fun δ δ0 _ => ?_
    obtain ⟨η, η0, less⟩ := exists_pos_mul_lt (NNReal.coe_pos.2 δ0) s.card
    obtain ⟨a, m, h⟩ := exists_column (J ⊓ Γ.sec (t + 2) (n + 1)) (img c) e pos η0
    replace h := h.resolve_left (none ⟨a, m, ·⟩)
    grw [Rk.triangle _ (img (a * emb K F e) ⊔ img c), Rk.finsetSup_le, s.sum_le_card_nsmul _ _ fun b _ => h b b.2, ← ENNReal.ofReal_nsmul, nsmul_eq_mul, less.le,
      Rk.sup_le_add, Rk_img, Rk_img, show rkOf (a * emb K F e) ≤ ‖e‖ from (rank_mul_le_right ..).trans (by simp), ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      ENNReal.ofReal_coe_nnreal, add_comm, add_comm (.ofReal ‖e‖ : ℝ≥0∞)]; rfl
  obtain ⟨y, idem, eq⟩ := saturated_iff_img.1 (Rk.closed_closure (⨆ a : ↥(J ⊓ Γ.sec (t + 2) (n + 1)), img a.1))
  rw [← Rk.closure_left, eq, Rk_img, ENNReal.ofReal_le_ofReal_iff (by positivity)] at small
  have null := dense (t + 1) (1 - y) fun a m => (eq.trans (Bezout.img_eq_ker idem)).le (Rk.le_closure _ (mem_iSup_of_mem ⟨a, m⟩ (mem_span_singleton_self a)))
  rw [← E.G.self_inf] at null
  have := (ENNReal.toReal_mono (E.ne_top (inf_le_of_left_le inf_le_right) _) (le_of_null null)).trans (E.leading_le (inf_le_inf_right _ inf_le_right))
  rw [rank_one_sub idem, sub_sub_cancel, ← div_le_iff₀' (by have := E.pos; positivity)] at this
  exact big.not_ge (this.trans small)

end Free

end FormsAsCovers.Summit.Far.Tiles

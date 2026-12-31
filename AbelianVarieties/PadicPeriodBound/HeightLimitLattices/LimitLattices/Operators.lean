import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitLattices.Sequences

open Filter Topology Matrix
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem Fintype

section Bd
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {h h' : ℝ}
theorem Bd.mono {t : Matrix κ ι ℝ} (b : Bd h t) (l : h ≤ h') : Bd h' t := fun v =>
  (b v).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (euclideanForm_nonneg v))
theorem Bd.neg {t : Matrix κ ι ℝ} (b : Bd h t) : Bd h (-t) := fun v => by
  rw [neg_mulVec, QuadraticMap.map_neg]; exact b v
end Bd

namespace Scale
variable {s : Scale} {k k' k'' : s.Amb} {t t' : AmbientOperator k' k}
theorem Close.symm : Close t t' → Close t' t
  | ⟨C, hC, m⟩ => ⟨C, hC, m.mono fun _ c => by simpa using c.neg⟩
end Scale

namespace Lim
open Scale
variable {A : Arith} {dg : Degree A} {C : ℝ} {s : Scale} {k k' k'' : s.Amb}
  (M : MorLaws A) (M' : MapLaws A) (Ln : LenLaws dg C) (Λ : Lim dg k) (Λ' : Lim dg k') (Λ'' : Lim dg k'')
  {t t' : AmbientOperator k' k} {X : Seq A k} {Y : Seq A k'}
theorem cls_eq {Y : Seq A k} (h : Adm X) (h' : Adm Y) (m : Mor X Y) (m' : Mor Y X) : Λ.cls X = Λ.cls Y :=
  le_antisymm (Λ.le_of_mor _ _ h h' m) (Λ.le_of_mor _ _ h' h m')
include M
theorem cls_congr {Y : Seq A k} (h : Adm X) (e : ∀ᶠ j in (s.U : Filter ℕ), X j = Y j) : Λ.cls X = Λ.cls Y :=
  Λ.cls_eq h (h.congr e) (.of_eq M h e) (.of_eq M (h.congr e) (e.mono fun _ => Eq.symm))
section
include Ln
theorem tendsto_mass : Tendsto (fun j => (card (k.k j) : ℝ) / s.w j) s.U (𝓝 (mass Λ.W)) := by
  have h := Λ.val_cls _ (Adm.top M k)
  rw [Λ.cls_top] at h
  have h' : s.NormalizedTendsto (fun j => s.r j * card (k.k j)) _ := h.of_near (k.sm.mu C) (.of_forall fun j => by
    rw [abs_sub_comm]; exact len_top Ln _ (s.r_pos j).le)
  exact Tendsto.congr (fun j => mul_div_mul_left _ _ (s.r_pos j).ne') h'
theorem rank_cls (ht : Tame t) (h : Adm X) (h' : Adm Y) :
    val (Λ'.cls (fun j => (X j).map (t j)) ⊔ Λ'.cls Y) +
      val (Λ.cls X ⊓ Λ.cls fun j => (Y j).comap (s.r j) (t j)) = val (Λ.cls X) + val (Λ'.cls Y) := by
  obtain ⟨C', hC', b⟩ := ht
  rw [← Λ'.cls_add _ _ (h.map M t) h', ← Λ.cls_meet _ _ h (h'.comap M t)]
  refine ((Λ'.val_cls _ ((h.map M t).add M h')).add (Λ.val_cls _ (h.meet M (h'.comap M t)))).unique
    (((Λ.val_cls _ h).add (Λ'.val_cls _ h')).of_near (((h.sm.add h'.sm).add k.sm).er hC' C) ?_)
  filter_upwards [h.1, h'.1, b] with j a a' b
  simpa only [sub_sub] using Ln.rank a a' (s.r_pos j).le (mul_nonneg hC' (s.et_pos j).le) b
theorem gc_cls (ht : Tame t) (h : Adm X) (h' : Adm Y) :
    Λ'.cls (fun j => (X j).map (t j)) ≤ Λ'.cls Y ↔ Λ.cls X ≤ Λ.cls fun j => (Y j).comap (s.r j) (t j) := by
  have e := rank_cls M Ln Λ Λ' ht h h'
  constructor <;> intro l
  · rw [sup_eq_right.2 l] at e
    exact inf_eq_left.1 (ValLat.eq_of_le_of_val_le inf_le_left (by linarith))
  · rw [inf_eq_left.2 l] at e
    exact sup_eq_right.1 (ValLat.eq_of_le_of_val_le le_sup_right (by linarith)).symm
theorem map_cls (ht : Tame t) (h : Adm X) : Λ.map Λ' t (Λ.cls X) = Λ'.cls fun j => (X j).map (t j) := by
  have key : ∀ X X' : Seq A k, Adm X → Adm X' → Λ.cls X = Λ.cls X' →
      Λ'.cls (fun j => (X j).map (t j)) ≤ Λ'.cls fun j => (X' j).map (t j) := fun X X' a a' e => by
    rw [gc_cls M Ln Λ Λ' ht a (a'.map M t), e, ← gc_cls M Ln Λ Λ' ht a' (a'.map M t)]
  exact le_antisymm (key _ _ (Λ.rep_adm _) h (Λ.cls_rep _)) (key _ _ h (Λ.rep_adm _) (Λ.cls_rep _).symm)
theorem comap_cls (ht : Tame t) (h : Adm Y) :
    Λ.comap Λ' t (Λ'.cls Y) = Λ.cls fun j => (Y j).comap (s.r j) (t j) := by
  have key : ∀ X X' : Seq A k', Adm X → Adm X' → Λ'.cls X = Λ'.cls X' →
      Λ.cls (fun j => (X j).comap (s.r j) (t j)) ≤ Λ.cls fun j => (X' j).comap (s.r j) (t j) := fun X X' a a' e => by
    rw [← gc_cls M Ln Λ Λ' ht (a.comap M t) a', ← e, gc_cls M Ln Λ Λ' ht (a.comap M t) a]
  exact le_antisymm (key _ _ (Λ'.rep_adm _) h (Λ'.cls_rep _)) (key _ _ h (Λ'.rep_adm _) (Λ'.cls_rep _).symm)
theorem gc (ht : Tame t) : GaloisConnection (Λ.map Λ' t) (Λ.comap Λ' t) := fun x y => by
  have e := gc_cls M Ln Λ Λ' ht (Λ.rep_adm x) (Λ'.rep_adm y)
  rwa [Λ.cls_rep, Λ'.cls_rep] at e
theorem rank (ht : Tame t) (x y) : val (Λ.map Λ' t x ⊔ y) + val (x ⊓ Λ.comap Λ' t y) = val x + val y := by
  have e := rank_cls M Ln Λ Λ' ht (Λ.rep_adm x) (Λ'.rep_adm y)
  rwa [Λ.cls_rep, Λ'.cls_rep] at e
theorem val_map_le (ht : Tame t) (x) : val (Λ.map Λ' t x) ≤ val x := by
  have e := rank M Ln Λ Λ' ht x ⊥
  rw [sup_bot_eq, RkLat.val_bot] at e
  linarith [RkLat.val_nonneg (x ⊓ Λ.comap Λ' t ⊥)]
end
include M'
open Classical in
theorem map_one (x) : Λ.map Λ (fun _ => 1) x = x := by
  have h := Λ.rep_adm x
  exact (Λ.cls_eq (h.map M _) h (.const M (h.map M _) le_rfl (h.1.mono fun _ c => (M'.one _ c).1))
    (.const M h zero_le_one (h.1.mono fun _ c => (M'.one _ c).2))).trans (Λ.cls_rep x)
include Ln in
theorem map_mul {u : AmbientOperator k'' k'} (ht : Tame t) (hu : Tame u) (x) :
    Λ.map Λ'' (fun j => u j * t j) x = Λ'.map Λ'' u (Λ.map Λ' t x) := by
  have h := Λ.rep_adm x
  obtain ⟨C', hC', b⟩ := ht
  have m := (h.1.and b).mono fun j c => M'.mul (u j) (s.r j) c.1 (mul_nonneg hC' (s.et_pos j).le) c.2
  refine Eq.trans ?_ (map_cls M Ln Λ' Λ'' hu (h.map M t)).symm
  exact Λ''.cls_eq (h.map M _) ((h.map M t).map M u)
    (.of M (h.map M _) hC' zero_le_one (fun _ => le_rfl) (m.mono fun _ c => c.2))
    (.const M ((h.map M t).map M u) le_rfl (m.mono fun _ c => c.1))
theorem map_add (ht : Tame t) (ht' : Tame t') (x) :
    Λ.map Λ' (fun j => t j + t' j) x ≤ Λ.map Λ' t x ⊔ Λ.map Λ' t' x := by
  have h := Λ.rep_adm x
  obtain ⟨C, hC, b⟩ := ht
  obtain ⟨C', hC', b'⟩ := ht'
  refine le_trans (Λ'.le_of_mor _ _ (h.map M _) ((h.map M t).add M (h.map M t')) ?_)
    (Λ'.cls_add _ _ (h.map M t) (h.map M t')).le
  refine .of M (h.map M _) (add_nonneg hC hC') zero_le_two (fun _ => le_rfl) ?_
  filter_upwards [h.1, b, b'] with j a b b'
  exact M'.add _ a (mul_nonneg (add_nonneg hC hC') (s.et_pos j).le) (b.mono (by nlinarith [s.et_pos j]))
    (b'.mono (by nlinarith [s.et_pos j]))
theorem map_smul {z : ℕ → ℝ} {C' : ℝ} (hz : ∀ᶠ j in (s.U : Filter ℕ), |z j| ≤ Real.exp (C' * s.et j)) (x) :
    Λ.map Λ' (fun j => z j • t j) x ≤ Λ.map Λ' t x := by
  have h := Λ.rep_adm x
  refine Λ'.le_of_mor _ _ (h.map M _) (h.map M t)
    (.of M (h.map M _) (abs_nonneg C') zero_le_one (fun _ => le_rfl) ?_)
  filter_upwards [h.1, hz] with j a b
  exact M'.smul _ _ _ a (mul_nonneg (abs_nonneg _) (s.et_pos j).le)
    (b.trans (Real.exp_le_exp.2 (by nlinarith [s.et_pos j, le_abs_self C'])))
theorem map_zero (x) : Λ.map Λ' (fun _ => 0) x = ⊥ := by
  have h := Λ.rep_adm x
  exact bot_unique ((Λ'.le_of_mor _ _ (h.map M _) (Adm.bot M k')
    (.const M (h.map M _) le_rfl (h.1.mono fun _ c => M'.zero _ c))).trans Λ'.cls_bot.le)
theorem map_close (c : Close t t') (x) : Λ.map Λ' t x = Λ.map Λ' t' x := by
  have h := Λ.rep_adm x
  have key : ∀ t t' : AmbientOperator k' k, Close t t' → Λ.map Λ' t x ≤ Λ.map Λ' t' x := fun t t' ⟨C, hC, b⟩ =>
    Λ'.le_of_mor _ _ (h.map M _) (h.map M _) (.of M (h.map M _) hC zero_le_one (fun _ => le_rfl)
      ((h.1.and b).mono fun j c => M'.close c.1 (s.r_pos j).le (mul_nonneg hC (s.et_pos j).le) c.2))
  exact le_antisymm (key _ _ c) (key _ _ c.symm)
open Classical in
include Ln in
theorem iso {u : AmbientOperator k k'} (ht : Tame t) (hu : Tame u) (c : Close (k := k) (k' := k) (fun j => u j * t j) fun _ => 1)
    (c' : Close (k := k') (k' := k') (fun j => t j * u j) fun _ => 1) :
    ∃ e : Λ.W ≃o Λ'.W, (∀ x, e x = Λ.map Λ' t x) ∧ (∀ y, e.symm y = Λ'.map Λ u y) ∧ ∀ x, val (e x) = val x := by
  have l : ∀ x, Λ'.map Λ u (Λ.map Λ' t x) = x := fun x => by
    rw [← map_mul M M' Ln Λ Λ' Λ ht hu, map_close M M' Λ Λ c, map_one M M']
  have r : ∀ x, Λ.map Λ' t (Λ'.map Λ u x) = x := fun x => by
    rw [← map_mul M M' Ln Λ' Λ Λ' hu ht, map_close M M' Λ' Λ' c', map_one M M']
  refine ⟨Equiv.toOrderIso ⟨_, _, l, r⟩ (gc M Ln Λ Λ' ht).monotone_l (gc M Ln Λ' Λ hu).monotone_l,
    fun _ => rfl, fun _ => rfl, fun x => le_antisymm (val_map_le M Ln Λ Λ' ht x) ?_⟩
  exact (congrArg val (l x)).ge.trans (val_map_le M Ln Λ' Λ hu _)
end Lim
end HeightLimitLattices

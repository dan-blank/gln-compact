import GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.Reductions

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Pretheory
open Carrier Index Model Model.Noise

variable {I : Index} {X : Primes} {A B : Carrier I} {n : I.N}

def Neutral (T : Pretheory I X) (Y : T.gen.Noise A) : Prop := ∀ ξ, T.Ht ξ Y 0

def Spans (T : Pretheory I X) (ξ H : I.K) (Y : T.gen.Noise B) (Z : T.loc.Noise B) : Prop :=
  ∃ (A : Carrier I) (f : A.Hom B) (W : T.gen.Noise A), T.Ht ξ W H ∧ Y = W.map f ∧ Z = (T.hat W).map f

structure Typical (T : Pretheory I X) (s : PrimeSet I) (δ : I.K) (Y : T.gen.Noise A) (Z : T.loc.Noise A) : Prop where
  ht : T.Ht (δ + s.logCard) Y 0
  same : ∀ᶠ p in s.family.ae, ∀ γ, ∀ δ' ≥ δ, (T.marking₂ p γ δ').Same (T.hat Y) Z

variable {T : Reductions I X} {Y Y' : T.gen.Noise A} {V : T.gen.Noise B} {Z Z' : T.loc.Noise A} {W : T.loc.Noise B}
  {ξ ξ' H H' δ c : I.K} {s : PrimeSet I}

namespace Ht

theorem nonneg (h : T.Ht ξ Y H) : 0 ≤ H := T.ht_nonneg h
theorem mono (h : T.Ht ξ Y H) (le : H ≤ H') : T.Ht ξ Y H' := T.ht_mono h le_rfl le
theorem raise (h : T.Ht ξ Y H) (le : ξ ≤ ξ') : T.Ht ξ' Y H := T.ht_mono h le le_rfl
theorem scale (h : T.Ht ξ Y H) (pos : 0 < c) (le : ξ ≤ ξ' + c.log) : T.Ht ξ' Y (c * H) := (T.ht_unit pos).1 (h.raise le)
theorem vanish' (h : T.Ht ξ Y H) (le : ∀ c : I.K, 0 < c → ξ + c.log ≤ ξ') : T.Ht ξ' Y 0 :=
  T.ht_closed fun ε pos => by
    have c : 0 < (H + 1) / ε := div_pos (by linarith [h.nonneg]) pos
    exact raise ((T.ht_unit c).2 (h.mono (by simp [pos.ne']))) (le _ c)
theorem vanish (h : T.Ht ξ Y H) (le : ξ + I.logU ≤ ξ') : T.Ht ξ' Y 0 :=
  h.vanish' fun c _ => by have := c.mul_log_le_logU 1; push_cast at this; linarith [le_abs_self c.log]

protected theorem bot : T.Ht ξ (⊥ : T.gen.Noise A) 0 := T.ht_bot ξ
protected theorem β (w) : T.Ht ξ (T.gen.β w) 0 := T.ht_β ξ w
theorem split (h : T.Ht ξ Y H) (f : A.Hom B) (k : T.Ht ξ V H') :
    ∃ H₁ H₂, T.Ht ξ (Y.pull f V) H₁ ∧ T.Ht ξ (Y.map f ⊔ V) H₂ ∧ H₁ + H₂ ≤ H + H' := by
  simpa only [zero_mul, add_zero] using T.ht_split f (c := 0) (δ := 0) (s := .window 0) h k (by simp)
protected theorem map (h : T.Ht ξ Y H) (f : A.Hom B) : T.Ht ξ (Y.map f) H :=
  let ⟨_, _, a, b, le⟩ := h.split f .bot; sup_bot_eq (Y.map f) ▸ b.mono (by linarith [a.nonneg])
protected theorem smul (h : T.Ht ξ Y H) (N : I.Z) : T.Ht ξ (N • Y) H := h.map _
protected theorem pull (h : T.Ht ξ Y H) (f : A.Hom B) (k : T.Ht ξ V H') : T.Ht ξ (Y.pull f V) (H + H') :=
  let ⟨_, _, a, b, le⟩ := h.split f k; a.mono (by linarith [b.nonneg])
protected theorem sup (h : T.Ht ξ Y H) (k : T.Ht ξ Y' H') : T.Ht ξ (Y ⊔ Y') (H + H') :=
  let ⟨_, _, a, b, le⟩ := h.split (.id A) k; map_id (Y := Y) ▸ b.mono (by linarith [a.nonneg])
protected theorem inf (h : T.Ht ξ Y H) (k : T.Ht ξ Y' H') : T.Ht ξ (Y ⊓ Y') (H + H') := h.pull (.id A) k
protected theorem prod (h : T.Ht ξ Y H) (k : T.Ht ξ V H') : T.Ht ξ (Y.prod V) (H + H') := (h.map _).sup (k.map _)
section
variable {Y : I.N → T.gen.Noise A} {H : I.N → I.K}

protected theorem pi (h : ∀ j < n, T.Ht ξ (Y j) (H j)) (hY : Internal Y := by fun_prop) (hH : Internal H := by fun_prop) :
    T.Ht ξ (.pi n Y) (n.sum H) := (T.ht_pi hY).2 ⟨H, hH, h, le_rfl⟩
protected theorem iInf (k : T.Ht ξ Y' H') (h : ∀ j < n, T.Ht ξ (Y j) (H j)) (hY : Internal Y := by fun_prop)
    (hH : Internal H := by fun_prop) : T.Ht ξ (Y'.iInf n Y) (H' + n.sum H) := k.pull _ (.pi h)

end

protected theorem box (w : A.Widths) (t) : T.Ht ξ (T.gen.box w t) 0 := by
  obtain ⟨n, v, -, g, hv, -, e⟩ := w.exists_frame t
  simpa [e] using (Ht.pi (T := T) (ξ := ξ) (n := n) (Y := fun j => T.gen.β (v j)) (H := fun _ => 0) fun _ _ => .β _).map g

theorem liouville (h : T.Ht ξ Y H) (f : A.Hom B) (k : T.Ht ξ V H') (le : ξ + c.log ≤ δ + s.logCard) :
    c * s.family.mean (fun p => T.loss p none δ f Y V) ≤ H + H' := by
  obtain ⟨_, _, a, b, le⟩ := T.ht_split f h k fun _ => le
  rw [← T.defect_eq]; linarith [a.nonneg, b.nonneg]

theorem typical (h : T.Ht (δ + s.logCard) Y 0) : T.Typical s δ Y (T.hat Y) := ⟨h, .of_forall fun _ _ _ _ => .rfl⟩

end Ht

namespace Neutral

protected theorem β (w) : T.Neutral (T.gen.β w) := fun _ => .β w
protected theorem map (h : T.Neutral Y) (f : A.Hom B) : T.Neutral (Y.map f) := fun ξ => (h ξ).map f
protected theorem smul (h : T.Neutral Y) (N : I.Z) : T.Neutral (N • Y) := h.map _
protected theorem pull (h : T.Neutral Y) (f : A.Hom B) (k : T.Neutral V) : T.Neutral (Y.pull f V) :=
  fun ξ => by simpa using (h ξ).pull f (k ξ)
protected theorem sup (h : T.Neutral Y) (k : T.Neutral Y') : T.Neutral (Y ⊔ Y') := fun ξ => by simpa using (h ξ).sup (k ξ)
protected theorem inf (h : T.Neutral Y) (k : T.Neutral Y') : T.Neutral (Y ⊓ Y') := h.pull (.id A) k
protected theorem prod (h : T.Neutral Y) (k : T.Neutral V) : T.Neutral (Y.prod V) := (h.map _).sup (k.map _)
protected theorem pi (h : T.Neutral Y) (n) : T.Neutral (.pi n fun _ => Y) :=
  fun ξ => by simpa using Ht.pi (n := n) (Y := fun _ => Y) (H := fun _ => 0) fun _ _ => h ξ

end Neutral

theorem Ht.spans (h : T.Ht ξ Y H) : T.Spans ξ H Y (T.hat Y) := ⟨A, .id A, Y, h, by simp⟩

namespace Spans

protected theorem map (h : T.Spans ξ H Y Z) (f : A.Hom B) : T.Spans ξ H (Y.map f) (Z.map f) :=
  let ⟨_, g, W, h, a, b⟩ := h; ⟨_, f.comp g, W, h, by simp [a, b, map_map]⟩
protected theorem smul (h : T.Spans ξ H Y Z) (N : I.Z) : T.Spans ξ H (N • Y) (N • Z) := h.map _
protected theorem sup (h : T.Spans ξ H Y Z) (k : T.Spans ξ H' Y' Z') : T.Spans ξ (H + H') (Y ⊔ Y') (Z ⊔ Z') :=
  let ⟨_, g, W, h, a, b⟩ := h; let ⟨_, g', W', k, c, d⟩ := k
  ⟨_, g.coprod g', W.prod W', h.prod k, by simp [a, b, c, d, map_coprod]⟩
protected theorem iSup {Y : I.N → T.gen.Noise A} {H : I.N → I.K} (h : ∀ j < n, T.Ht ξ (Y j) (H j)) (f : I.N → A.Hom B)
    (hY : Internal Y := by fun_prop) (hH : Internal H := by fun_prop) (hf : Internal f := by fun_prop) :
    T.Spans ξ (n.sum H) (.iSup n fun j => (Y j).map (f j)) (.iSup n fun j => (T.hat (Y j)).map (f j)) :=
  ⟨_, .sumOfComponentHoms n f, .pi n Y, .pi h, (map_sumOfComponentHoms).symm, by rw [T.hat_pi, map_sumOfComponentHoms]⟩
theorem multiples (h : T.Ht ξ Y H) (n : I.N) (N : I.N → I.Z) (hN : Internal N := by fun_prop) :
    T.Spans ξ (n * H) (.iSup n fun j => N j • Y) (.iSup n fun j => N j • T.hat Y) :=
  n.sum_const H ▸ Spans.iSup (Y := fun _ => Y) (H := fun _ => H) (fun _ _ => h) fun j => N j • Hom.id A
theorem le (h : T.Spans ξ H Y Z) : Z ≤ T.hat Y := let ⟨_, _, _, _, a, b⟩ := h; b ▸ T.hat_map a.ge
theorem isImage (h : T.Spans ξ H Y Z) : T.IsImage Z := let ⟨_, _, _, _, _, b⟩ := h; ⟨_, _, _, b⟩
theorem ht (h : T.Spans ξ H Y Z) : T.Ht ξ Y H := let ⟨_, g, _, h, a, _⟩ := h; a ▸ h.map g

theorem liouville (h : T.Spans ξ H Y Z) (le : ξ + c.log ≤ δ + s.logCard) :
    T.Ht ξ Y (H - c * s.family.mean fun p => (T.marking₂ p none δ).gap (T.hat Y) Z) := by
  obtain ⟨_, g, W, h, rfl, rfl⟩ := h
  obtain ⟨_, _, a, b, le⟩ := T.ht_split g h .bot fun _ => le
  simp only [T.defect_eq, T.loss_eq_sup, T.hat_bot, sup_bot_eq] at le b
  exact b.mono (by linarith [a.nonneg])

theorem typical (h : T.Spans (δ + s.logCard) 0 Y Z) : T.Typical s δ Y Z := by
  have := h.isImage
  refine ⟨h.ht, (s.family.ae_eq_zero (f := fun p => (T.marking₂ p none δ).gap (T.hat Y) Z) (fun _ _ => Rank.gap_nonneg ..)
    (by simpa using (h.liouville (c := 1) (δ := δ) (s := s) (by simp)).nonneg)).mono fun p z γ δ' le => .of_le ?_ (Rank.gap_of_le _ h.le).le⟩
  exact (T.coker_anti p γ Z h.le le).trans ((T.gap_le_none ..).trans_eq (by rw [z, mul_zero]))

end Spans

namespace Typical

protected theorem β (w) : T.Typical s δ (T.gen.β w) (T.loc.β w) := T.hat_β w ▸ (Ht.β w).typical
protected theorem bot : T.Typical s δ (⊥ : T.gen.Noise A) ⊥ := T.hat_bot (A := A) ▸ Ht.bot.typical
protected theorem map (h : T.Typical s δ Y Z) (f : A.Hom B) : T.Typical s δ (Y.map f) (Z.map f) :=
  ⟨h.ht.map f, (h.same.and (h.ht.spans.map f).typical.same).mono fun _ h γ δ le => (h.2 γ δ le).trans ((h.1 γ δ le).map f)⟩
protected theorem smul (h : T.Typical s δ Y Z) (N : I.Z) : T.Typical s δ (N • Y) (N • Z) := h.map _
protected theorem pull (h : T.Typical s δ Y Z) (f : A.Hom B) (k : T.Typical s δ V W) :
    T.Typical s δ (Y.pull f V) (Z.pull f W) := by
  refine ⟨by simpa using h.ht.pull f k.ht, ?_⟩
  have := (h.ht.spans.map f).sup k.ht.spans
  rw [add_zero] at this
  filter_upwards [h.same, k.same, this.typical.same] with p a b c γ δ le
  exact .trans ⟨Rank.gap_of_le _ (T.hat_pull_le ..), by rw [← T.loss_eq_pull, T.loss_eq_sup, (c γ δ le).1]⟩
    ((a γ δ le).pull f (b γ δ le))
protected theorem sup (h : T.Typical s δ Y Z) (k : T.Typical s δ Y' Z') : T.Typical s δ (Y ⊔ Y') (Z ⊔ Z') := by
  have := h.ht.spans.sup k.ht.spans
  rw [add_zero] at this
  refine ⟨this.ht, ?_⟩
  filter_upwards [h.same, k.same, this.typical.same] with p a b c γ δ le using (c γ δ le).trans ((a γ δ le).sup (b γ δ le))
protected theorem inf (h : T.Typical s δ Y Z) (k : T.Typical s δ Y' Z') : T.Typical s δ (Y ⊓ Y') (Z ⊓ Z') := h.pull _ k
protected theorem prod (h : T.Typical s δ Y Z) (k : T.Typical s δ V W) : T.Typical s δ (Y.prod V) (Z.prod W) :=
  (h.map _).sup (k.map _)
protected theorem iInf (k : T.Typical s δ Y' Z') {Y : I.N → T.gen.Noise A} (h : ∀ j < n, T.Ht (δ + s.logCard) (Y j) 0)
    (hY : Internal Y := by fun_prop) : T.Typical s δ (Y'.iInf n Y) (Z'.iInf n fun j => T.hat (Y j)) :=
  k.pull _ (T.hat_pi hY ▸ Ht.typical (by simpa using Ht.pi (H := fun _ => 0) h))

theorem forall_lt {Y : I.N → T.gen.Noise A} {Z : I.N → T.loc.Noise A} {δ : I.N → I.K}
    (h : ∀ j < n, T.Typical s (δ j) (Y j) (Z j)) (hY : Internal Y := by fun_prop) (hZ : Internal Z := by fun_prop)
    (hδ : Internal δ := by fun_prop) : ∀ᶠ p in s.family.ae, ∀ j < n, ∀ γ, (T.marking₂ p γ (δ j)).Same (T.hat (Y j)) (Z j) := by
  have (γ : Option X.G) := s.family.ae_forall n (G := fun _ _ => 0)
    (F := fun p j => max ((T.marking₂ p γ (δ j)).gap (T.hat (Y j)) (Z j)) ((T.marking₂ p γ (δ j)).gap (Z j) (T.hat (Y j))))
    fun j lt => (h j lt).same.mono fun _ h => max_le (h γ _ le_rfl).1.le (h γ _ le_rfl).2.le
  exact (Filter.eventually_all.2 this).mono fun _ h j lt γ => (max_le_iff.1 (h γ j lt)).elim .of_le

theorem gap_eq (h : T.Typical s δ Y Z) (k : T.Typical s δ Y' Z') :
    ∀ᶠ p in s.family.ae, ∀ γ, ∀ δ' ≥ δ, (T.marking₂ p γ δ').gap Z Z' = T.rk.gap Y Y' := by
  filter_upwards [(h.sup k).same, k.same] with p a b γ δ le
  simp [Rank.gap, ← (a γ δ le).dim_eq, ← (b γ δ le).dim_eq]

theorem mean_gap (h : T.Typical s δ Y Z) (k : T.Typical s δ Y' Z') (γ) :
    s.family.mean (fun p => (T.marking₂ p γ δ).gap Z Z') = T.rk.gap Y Y' := by
  have : ∀ᶠ p in s.family.ae, (T.marking₂ p γ δ).gap Z Z' = T.rk.gap Y Y' := (h.gap_eq k).mono fun _ h => h γ δ le_rfl
  rw [s.family.mean_congr_ae this, Family.mean_const]

end Typical
end FiniteCoverTheory.DivisibilityMarkings.Pretheory

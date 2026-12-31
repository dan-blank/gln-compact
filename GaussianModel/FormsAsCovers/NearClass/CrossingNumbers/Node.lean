import GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.WeightedCycles
import GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.WeightRestriction
import GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.FarTestsCommute

namespace FormsAsCovers.Near.Cross
open Filter Tests Tests.Space Tests.Sheaves Finset
open MvPolynomial (X)
variable {P Λ : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P} (π : Patch Y k Λ) {w ψ : Weight Λ} {A B S Z z Ω : P → ℝ}

variable {π} in
theorem isFar_act {T χ t} (h : π.IsFar T w Z χ t) (x) : π.IsFar T w Z (T.act x χ) (T.act x t) where
  additive := (thick_liesOn Z).additive_act h.additive x
  cycle {i j M} a b := by
    rw [((thick_liesOn Z).and (thick_liesOn (π.piece i j))).act_congr (fun _ m => h.cycle m.1 m.2) x ⟨a, b⟩, op_apply, ← Module.End.mul_apply,
      ← map_mul, mul_comm, map_mul]; rfl
  main := h.main.imp fun _ e M m => by simpa using (thick_liesOn _).act_congr (χ' := 0) e x m

theorem isFrame_inf {e a} (h : Y.IsFrame (k := k) e a) (d : z ∈ Y.Div) (n : 0 ≤ z) : Y.IsFrame (e ⊓ z) (a · ⊓ z) where
  div i := inf_div (h.div i) d
  nonneg i p := le_min (h.nonneg i p) (n p)
  le i p := min_le_min_right _ (h.le i p)
  zero p := (h.zero p).imp fun i e => by simpa [e] using n p
  flat i j := (h.flat i j).imp fun v ⟨c, eq⟩ => ⟨c, fun p m => by
    have := @eq p
    simp only [Set.mem_ofPred_eq, Pi.inf_apply, Pi.sub_apply] at m this ⊢; grind⟩

def clip (d : z ∈ Y.Div) (n : 0 ≤ z) : Patch Y k Λ :=
  { π with
    e := π.e ⊓ z, a := (π.a · ⊓ z), b := (π.b · ⊓ z), left := isFrame_inf π.left d n, right := isFrame_inf π.right d n
    isLabel := ⟨inf_div π.isLabel.div d, le_inf π.isLabel.nonneg n, π.isLabel.compact.imp fun _ h => ⟨h.1, fun p q => h.2 p (lt_min_iff.1 q).1⟩,
      fun d b => π.isLabel.weighs d (b.trans (.of_le (le_inf π.isLabel.nonneg n) inf_le_left))⟩
    twice p j l m := by
      have := π.left.nonneg j p; have := π.right.nonneg j p; have : 0 ≤ z p := n p
      simp only [Pi.inf_apply] at l m ⊢
      exact (π.twice p j (by grind) (by grind)).imp fun i h => ⟨h.1, by grind⟩ }

theorem clip_piece_le_and_form_sub_mem_null (d : z ∈ Y.Div) (n : 0 ≤ z) (w i j) : (∀ p, 0 < (clip π d n).piece i j p → (clip π d n).piece i j p ≤ π.piece i j p) ∧
    π.form w i j - (clip π d n).form w i j ∈ Y.null ((clip π d n).piece i j) := by
  have e (p) (q : 0 < (clip π d n).piece i j p) : π.a i p = (clip π d n).a i p ∧ π.b j p = (clip π d n).b j p := by
    rw [Patch.piece_pos] at q; simp only [clip, Pi.inf_apply] at q ⊢; grind
  refine ⟨fun p q => ?_, ?_⟩
  · simp only [Patch.piece, Pi.sub_apply, Pi.sup_apply, e p q]; exact sub_le_sub_right (min_le_left ..) _
  rw [Space.mem_null, map_sub, sub_eq_zero]
  simp only [Patch.form, map_sub, map_mul, map_pow, map_neg, map_geom, mk_X]
  rw [cls_congr (fun p q => (e p q).1) (π.left.div i) ((clip π d n).left.div i), cls_congr (fun p q => (e p q).2) (π.right.div j) ((clip π d n).right.div j),
    cls_congr (u := weigh π.label w _) (v := weigh (clip π d n).label w _) (fun p q => congrArg (w (π.label p) * ·) (e p q).1) (π.weigh_a w i) ((clip π d n).weigh_a w i),
    cls_congr (u := weigh π.label w _) (v := weigh (clip π d n).label w _) (fun p q => congrArg (w (π.label p) * ·) (e p q).2) (π.weigh_b w j) ((clip π d n).weigh_b w j)]

theorem signed_deep (three : 3 ≤ k) (d : z ∈ Y.Div) (n : 0 ≤ z) (big : Below z Ω) (b : B ∈ Y.small .univ Ω) (dS : S ∈ Y.Div) (dZ : Z ∈ Y.Div) (le : S ≤ Z)
    (h : ∀ p, 0 < S p → 0 < π.e p → w (π.label p) ≠ 0 → B p = ψ (π.label p) * z p ∧ z p ≤ π.e p + π.main p) :
    ∀ᶠ T in Y.rich, ∀ F : T.Formal Ω, F.In (T.LiesOn S) → ∀ a χ t t', T.IsTest (T.LiesOn Z) a χ → π.IsFar T w Z χ t → π.IsFar T (ψ * w) Z χ t' →
      F.signed B t = F.signed z t' := by
  let ρ := clip π d n
  have bΩ : Below ρ.e Ω := (Below.of_le ρ.isLabel.nonneg inf_le_right).trans big
  obtain ⟨G, g⟩ := ρ.exists_split ρ.isLabel.div ρ.isLabel.nonneg (.of_le ρ.isLabel.nonneg le_rfl)
  have bG (x) : Below (G x) ρ.e := (g.below x).trans (.of_le (ρ.piece_nonneg _ _) (ρ.piece_le _ _))
  have key {B} {φ w : Weight Λ} (b : B ∈ Y.small .univ Ω) (h : ∀ p, 0 < S p → 0 < π.e p → w (π.label p) ≠ 0 → B p = φ (π.label p) * z p ∧ z p ≤ π.e p + π.main p) :
      ∀ᶠ T in Y.rich, ∀ F : T.Formal Ω, F.In (T.LiesOn S) → ∀ a χ t, T.IsTest (T.LiesOn Z) a χ → π.IsFar T w Z χ t →
        F.signed B t = ∑ x, F.signed (weigh π.label φ (G x)) (T.op (ρ.form w x.1 x.2) χ) := by
    have sm (x) : weigh π.label φ (G x) ∈ Y.small .univ Ω := mem_small.2 ⟨ρ.isLabel.weigh_div φ (g.div x) (bG x), ρ.weigh_below φ (bG x) ((bG x).trans bΩ)⟩
    have r := sub_mem b (sum_mem (t := univ) fun x _ => sm x)
    have dabs {u} (m : u ∈ Y.small .univ Ω) : S ⊓ |u| ∈ Y.Div := inf_div dS (sup_div m.1 (neg_mem m.1))
    obtain ⟨c, c0, hc⟩ := π.exists_weight_le φ
    filter_upwards [eventually_signed_sum (S := S) univ (fun x _ => sm x) r, eventually_signed_congr dS r, eventually_all.2 fun x => eventually_signed_congr dS (sm x),
      eventually_all.2 fun x : _ × _ => let ⟨c, _, l⟩ := ρ.weigh_below φ (bG x) (g.below x)
        eventually_null (null_of_le (clip_piece_le_and_form_sub_mem_null π d n w x.1 x.2).2 (c + 1) fun p _ => inf_le_right.trans ((l p).trans
          (mul_le_mul_of_nonneg_right (by simp) (ρ.piece_nonneg _ _ p)))) (dabs (sm x)),
      π.vanishes (w := w) dZ (dabs r) c0 fun p q e ne => by
        obtain ⟨eq, l⟩ := h p (lt_min_iff.1 q).1 e ne
        have : (B - ∑ x, weigh π.label φ (G x)) p = φ (π.label p) * (z p - min (π.e p) (z p)) := by
          simp only [Pi.sub_apply, Finset.sum_apply, weigh, ← mul_sum, eq]; rw [← Finset.sum_apply, g.sum, mul_sub]; rfl
        simp only [Pi.inf_apply, Pi.abs_apply, this, abs_mul, lt_min_iff] at q ⊢
        have := pos_of_mul_pos_right q.2 (abs_nonneg _)
        exact (min_le_right ..).trans (mul_le_mul (hc p e) (by clear * - this l; grind) (abs_nonneg _) c0)] with T sum rest each null zero F f a χ t test far
    have s := sum F f t (far.additive.mono fun _ m => m.mono fun p _ => le p)
    rw [add_sub_cancel, rest F f t 0 fun N m => zero a χ t (test.mono fun _ m => m.mono fun _ _ => inf_le_left) far N (m.mono fun p _ => inf_le_left.trans (le p)) m,
      map_zero, add_zero] at s
    refine s.trans (sum_congr rfl fun x _ => each x F f _ _ fun N m => ?_)
    obtain ⟨c, c0, l⟩ := ρ.weigh_below φ (bG x) (g.below x)
    have on {N} (m : T.LiesOn (S ⊓ |weigh π.label φ (G x)|) N) : T.LiesOn Z N := m.mono fun p _ => inf_le_left.trans (le p)
    have piece := m.of_le (D' := ρ.piece x.1 x.2) c (fun p _ => inf_le_right.trans (l p)) c0
    rw [far.cycle (on m) (piece.mono (clip_piece_le_and_form_sub_mem_null π d n w x.1 x.2).1)]
    simpa [sub_eq_zero] using null x (test.mono fun _ => on) m
  filter_upwards [key b h, key (φ := 1) (w := ψ * w) (mem_small.2 ⟨d, big⟩) fun p q e ne => ⟨by simp, (h p q e (right_ne_zero_of_mul ne)).2⟩,
    eventually_all.2 fun x => smul_rel_eq.1 (ρ.move_rel_form ψ dS bΩ (mem_small.2 ⟨g.div x, bG x⟩) three w x.1 x.2)] with T e e' move F f a χ t t' test far far'
  rw [e F f a χ t test far, e' F f a χ t' test far']
  refine sum_congr rfl fun x _ => (move x F f a χ (test.mono fun _ m => m.mono fun p _ => le p)).trans ?_
  congr 2; ext; simp [weigh]

end FormsAsCovers.Near.Cross

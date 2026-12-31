/- The checker for the link between the real graph, circles and all, and the numbered places. A yes gives `Folded`, so the stretch is what falls in the real graph. -/
import Groups
namespace Struct
/-- The real graph with witnesses; nobody has to trust those. Edge `e` goes from `src e` to `tgt e`; `hit e`: the edge of the table it became; `back j`: an edge
that became edge `j` (from the outside: a root); `head p`: a node of circle `p`; `de`, `ue`: an edge into a node from nearer the head, and one from it to nearer the head. -/
structure Raw where
  m : Nat
  k : Nat
  r : Nat
  src : Nat → Nat
  tgt : Nat → Nat
  hit : Nat → Nat
  place : Nat → Nat
  root : Nat → Nat
  rhit : Nat → Nat
  back : Nat → Nat
  head : Nat → Nat
  de : Nat → Nat
  df : Nat → Nat
  ue : Nat → Nat
  uf : Nat → Nat
namespace Raw
open Table
variable (g : Raw) (t : Table)
def Rel (u v : Nat) : Prop := ∃ e < g.k, g.src e = u ∧ g.tgt e = v
def Root (v : Nat) : Prop := ∃ i < g.r, g.root i = v
def at_ (v : Nat) : Nat := if v < g.m then g.place v else 0
def isEdge (p q j : Nat) : Bool := p < t.n && t.start p ≤ j && j < t.start (p + 1) && t.tgt j = q
def okEdge (e : Nat) : Bool := g.at_ (g.src e) = 0 || (g.at_ (g.tgt e) ≠ 0 && (g.at_ (g.src e) = g.at_ (g.tgt e) || isEdge t (g.at_ (g.src e)) (g.at_ (g.tgt e)) (g.hit e)))
def okRoot (i : Nat) : Bool := g.at_ (g.root i) ≠ 0 && isEdge t 0 (g.at_ (g.root i)) (g.rhit i)
def okBack (p j : Nat) : Bool := t.tgt j ≠ 0 && (if p = 0 then g.back j < g.r && g.at_ (g.root (g.back j)) = t.tgt j
  else g.back j < g.k && g.at_ (g.src (g.back j)) = p && g.at_ (g.tgt (g.back j)) = t.tgt j)
def okNode (v : Nat) : Bool := g.at_ v = 0 || v = g.head (g.at_ v) ||
  (g.de v < g.k && g.tgt (g.de v) = v && g.at_ (g.src (g.de v)) = g.at_ v && g.df (g.src (g.de v)) < g.df v &&
   g.ue v < g.k && g.src (g.ue v) = v && g.at_ (g.tgt (g.ue v)) = g.at_ v && g.uf (g.tgt (g.ue v)) < g.uf v)
def check : Bool := below g.k (g.okEdge t) && below g.r (g.okRoot t) && below g.m g.okNode &&
  below t.n fun p => between (t.start p) (t.start (p + 1) - t.start p) (g.okBack t p)
end Raw
open Raw Table
variable {g : Raw} {t : Table}
theorem isEdge_ok {p q j} (h : isEdge t p q j = true) : t.Edge p q := by
  simp only [isEdge, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1.1, j, h.1.1.2, h.1.2, h.2⟩
theorem Star.trans {E a b c} (h : Star E a b) (h' : Star E b c) : Star E a c := by
  rcases h' with rfl | h'
  · exact h
  · exact .inr (Plus.append h h')
/-- **A yes of the checker is `Folded`.** -/
theorem folded_of_check (h : g.check t = true) : Folded g.Rel g.Root t.Edge g.at_ := by
  simp only [Raw.check, Bool.and_eq_true, below_iff, between_iff] at h
  obtain ⟨⟨⟨he, hr⟩, hn⟩, hb⟩ := h
  have small : ∀ v, g.at_ v ≠ 0 → v < g.m := fun v h => by unfold at_ at h; split at h; assumption; exact absurd rfl h
  have node : ∀ v, g.at_ v ≠ 0 → v = g.head (g.at_ v) ∨ ((g.de v < g.k ∧ g.tgt (g.de v) = v ∧ g.at_ (g.src (g.de v)) = g.at_ v ∧ g.df (g.src (g.de v)) < g.df v) ∧
      g.ue v < g.k ∧ g.src (g.ue v) = v ∧ g.at_ (g.tgt (g.ue v)) = g.at_ v ∧ g.uf (g.tgt (g.ue v)) < g.uf v) := by
    intro v h; have := hn v (small v h)
    simp only [okNode, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    rcases this with (c | c) | c
    · exact absurd c h
    · exact .inl c
    · obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := c; exact .inr ⟨⟨a1, a2, a3, a4⟩, a5, a6, a7, a8⟩
  have down : ∀ p, p ≠ 0 → ∀ n v, g.df v < n → g.at_ v = p → Star (fun a b => g.Rel a b ∧ g.at_ b = p) (g.head p) v := by
    intro p hp n; induction n with
    | zero => intro v h; omega
    | succ n ih =>
      intro v h hv; rcases node v (hv ▸ hp) with c | ⟨⟨a, b, c, d⟩, _⟩
      · exact .inl (by rw [← hv]; exact c.symm)
      · exact .inr ((ih _ (by omega) (c.trans hv)).snoc ⟨⟨_, a, rfl, b⟩, hv⟩)
  have upw : ∀ p, p ≠ 0 → ∀ n v, g.uf v < n → g.at_ v = p → Star (fun a b => g.Rel a b ∧ g.at_ b = p) v (g.head p) := by
    intro p hp n; induction n with
    | zero => intro v h; omega
    | succ n ih =>
      intro v h hv; rcases node v (hv ▸ hp) with c | ⟨_, a, b, c, d⟩
      · exact .inl (by rw [← hv]; exact c)
      · exact Star.trans (.inr (.one ⟨⟨_, a, b, rfl⟩, c.trans hv⟩)) (ih _ (by omega) (c.trans hv))
  constructor
  · rintro v ⟨i, hi, rfl⟩; have := hr i hi; simp only [okRoot, Bool.and_eq_true, decide_eq_true_eq] at this; exact ⟨this.1, isEdge_ok this.2⟩
  · rintro u v ⟨e, h, rfl, rfl⟩ hu; have := he e h
    simp only [okEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    rcases this with c | ⟨a, b⟩; · exact absurd c hu
    exact ⟨a, b.imp id isEdge_ok⟩
  · rintro p q ⟨hp, j, h1, h2, rfl⟩; have := hb p hp j h1 (by omega)
    simp only [okBack, Bool.and_eq_true, decide_eq_true_eq] at this
    refine ⟨this.1, ?_⟩; have h := this.2; split at h <;> rename_i c <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    · exact .inl ⟨c, _, ⟨_, h.1, rfl⟩, h.2⟩
    · exact .inr ⟨c, _, _, ⟨_, h.1.1, rfl, rfl⟩, h.1.2, h.2⟩
  · intro u v hu e; exact Star.trans (upw _ hu _ u (Nat.lt_succ_self _) rfl) (down _ hu _ v (Nat.lt_succ_self _) e.symm)
/-- **Both checks say yes: what falls in the real graph when circle `x` goes is the stretch of `x`.** -/
theorem real_stretch_ok (h : t.check = true) (h' : g.check t = true) {x} (h0 : 0 < x) {v} (hv : g.at_ v < t.n) (lv : g.at_ v ≠ 0) :
    ¬ RawReach g.Rel g.Root (g.at_ · = x) v ↔ x ≤ g.at_ v ∧ g.at_ v < t.stop x := by
  rw [folded_ok (folded_of_check h') (by omega), ← stretch_ok h h0 hv, Falls]
  exact ⟨fun n => ⟨live (good_of_check h).1 hv, fun r => n ⟨lv, r⟩⟩, fun n r => n.2 r.2⟩
end Struct

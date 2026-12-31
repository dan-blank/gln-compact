import GaussianModel.FormsAsCovers.NearClass.InverseImage.Defs
import Mathlib.Analysis.Convex.Deriv

noncomputable section

namespace FormsAsCovers.Infinity.True.Inverse

open Tests Near.Inverse Set

variable {P ι : Type} [AddCommGroup ι] {Y : Space P} {w : ι →+ ℝ} {u v : P × ℝ → ℝ} {γ g : P → ℝ} {t c η M : ℝ}

theorem mem_congr {f : P → ℝ} (h : f ∈ Y.Convex) (e : ∀ p, g p = f p) : g ∈ Y.Convex := funext e ▸ h

variable (Y w) in
inductive Over : (P × ℝ → ℝ) → Prop
  | term {g : P → ℝ} (k : ι) : g ∈ Y.Convex → Over fun x => g x.1 + w k * x.2
  | sup {u v : P × ℝ → ℝ} : Over u → Over v → Over (u ⊔ v)

variable (Y) in
abbrev Whole := Over Y (Int.castAddHom ℝ)

namespace Over

theorem congr (h : Over Y w u) (e : ∀ x, v x = u x) : Over Y w v := funext e ▸ h

theorem old (h : g ∈ Y.Convex) : Over Y w (g ∘ Prod.fst) := (term 0 h).congr (by simp)

theorem zero : Over Y w 0 := old (zero_mem _)

theorem add (h : Over Y w u) (k : Over Y w v) : Over Y w (u + v) := by
  induction h with
  | sup _ _ a b => exact (a.sup b).congr fun _ => (max_add_add_right ..).symm
  | term i h => induction k with
    | sup _ _ a b => exact (a.sup b).congr fun _ => (max_add_add_left ..).symm
    | term j k => exact (term (i + j) (add_mem h k)).congr fun _ => by simp; ring

theorem nsmul (h : Over Y w u) (n : ℕ) : Over Y w (n • u) := by
  induction n with
  | zero => simpa using zero
  | succ n ih => exact succ_nsmul u n ▸ ih.add h

theorem smul (h : Over Y (.id ℝ) u) (p : 0 ≤ c) (m : ℝ) : Over Y (.id ℝ) fun x => c * u (x.1, m * x.2) := by
  induction h with
  | sup _ _ a b => exact (a.sup b).congr fun _ => mul_max_of_nonneg _ _ p
  | term i h => exact (term (c * i * m) (Y.Convex.smul_mem p h)).congr fun _ => by simp; ring

theorem exists_finset (h : Over Y w u) : ∃ s : Finset ((P → ℝ) × ℝ), (∀ i ∈ s, i.1 ∈ Y.Convex ∧ ∀ p υ, i.1 p + i.2 * υ ≤ u (p, υ)) ∧
    ∀ p υ, ∃ i ∈ s, u (p, υ) ≤ i.1 p + i.2 * υ := by
  classical
  induction h with
  | @term g k h => exact ⟨{(g, w k)}, by simpa, by simp⟩
  | @sup u v _ _ a b =>
    obtain ⟨⟨s, a, e⟩, t, b, f⟩ := And.intro a b
    refine ⟨s ∪ t, Finset.forall_mem_union.2 ⟨fun i m => (a i m).imp_right fun h p υ => le_max_of_le_left (h p υ),
      fun i m => (b i m).imp_right fun h p υ => le_max_of_le_right (h p υ)⟩, fun p υ => ?_⟩
    obtain l | l := le_total (u (p, υ)) (v (p, υ))
    exacts [(f p υ).imp fun _ h => ⟨Finset.mem_union_right _ h.1, max_le (l.trans h.2) h.2⟩,
      (e p υ).imp fun _ h => ⟨Finset.mem_union_left _ h.1, max_le h.2 (l.trans h.2)⟩]

open Finset in
theorem slice_mem [Nonempty P] (h : Over Y w u) (m : t ∈ weights u) : Near.Inverse.slice u t ∈ Y.Convex := by
  classical
  obtain ⟨s, le, ge⟩ := h.exists_finset
  let I := {p ∈ s ×ˢ s | p.1.2 ≤ t ∧ t ≤ p.2.2}
  have mean p (m : p ∈ I) : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a * p.1.2 + b * p.2.2 = t := Icc_subset_segment (𝕜 := ℝ) (mem_filter.1 m).2
  choose! a b pa pb one eq using mean
  have key p c (l : ∀ υ, c ≤ u (p, υ) - t * υ) : ∃ i ∈ I, c ≤ a i * i.1.1 p + b i * i.2.1 p := by
    by_contra! n
    have mem {φ ψ} (m : φ ∈ s) (k : ψ ∈ s) (x : φ.2 ≤ t) (y : t ≤ ψ.2) : (φ, ψ) ∈ I := mem_filter.2 ⟨mk_mem_product m k, x, y⟩
    obtain ⟨υ, x, y⟩ := Finset.exists_between' (({φ ∈ s | φ.2 < t}).image fun φ => (φ.1 p - c) / (t - φ.2))
      (({φ ∈ s | t < φ.2}).image fun φ => (c - φ.1 p) / (φ.2 - t)) <| by
      simp only [Finset.forall_mem_image, mem_filter]
      rintro φ ⟨m, x⟩ ψ ⟨k, y⟩
      have i := mem m k x.le y.le
      have n := n _ i; have e := eq _ i; have o := eq_sub_of_add_eq (one _ i)
      rw [div_lt_div_iff₀ (by simpa) (by simpa), ← e]
      rw [o] at n ⊢
      linarith [mul_lt_mul_of_pos_left n (sub_pos.2 (x.trans y))]
    simp only [Finset.forall_mem_image, mem_filter] at x y
    obtain ⟨φ, m, e⟩ := ge p υ
    replace l := l υ
    obtain k | k | k := lt_trichotomy φ.2 t
    · linarith [(div_lt_iff₀ (by simpa)).1 (x ⟨m, k⟩)]
    · have i := mem m m k.le k.ge
      have := n _ i
      rw [← add_mul, one _ i] at this; rw [k] at e; linarith
    · linarith [(lt_div_iff₀ (by simpa)).1 (y ⟨m, k⟩)]
  replace key p := key p _ (ciInf_le (m p))
  have ne : I.Nonempty := (key (Classical.arbitrary P)).imp fun _ => And.left
  refine mem_congr (sup'_mem (Y.Convex : Set (P → ℝ)) (fun _ h _ k => Y.sup_mem h k) I ne (fun i => a i • i.1.1 + b i • i.2.1) fun i m =>
    have k := mem_product.1 (mem_filter.1 m).1
    add_mem (Y.Convex.smul_mem (pa i m) (le _ k.1).1) (Y.Convex.smul_mem (pb i m) (le _ k.2).1)) fun p => ?_
  rw [Finset.sup'_apply]
  refine le_antisymm ((le_sup'_iff _).2 (key p)) (sup'_le _ _ fun i m => le_ciInf fun υ => ?_)
  have k := mem_product.1 (mem_filter.1 m).1
  have x := mul_le_mul_of_nonneg_left ((le _ k.1).2 p υ) (pa i m)
  have y := mul_le_mul_of_nonneg_left ((le _ k.2).2 p υ) (pb i m)
  change a i * i.1.1 p + b i * i.2.1 p ≤ _
  linear_combination x + y + u (p, υ) * one i m - υ * eq i m

end Over

variable (Y γ) in
structure Closed : Prop where
  nonneg (p : P) : 0 ≤ γ p
  bound {g : P → ℝ} : g ∈ Y.Convex → ∃ M, ∀ p, |g p| ≤ M * γ p
  limit {g : P → ℝ} : (∀ ε > 0, ∃ f ∈ Y.Convex, ∀ p, |g p - f p| ≤ ε * γ p) → g ∈ Y.Convex

variable (Y γ) in
def IsLimit (u : P × ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∃ v, Over Y (.id ℝ) v ∧ ∀ x, |u x - v x| ≤ ε * (γ x.1 + |x.2|)

namespace IsLimit

theorem congr (h : IsLimit Y γ u) (e : ∀ x, v x = u x) : IsLimit Y γ v := funext e ▸ h

theorem of_over (z : ∀ p, 0 ≤ γ p) (h : Over Y (.id ℝ) u) : IsLimit Y γ u := fun _ _ => ⟨u, h, fun x => by have := z x.1; rw [sub_self, abs_zero]; positivity⟩

theorem add (h : IsLimit Y γ u) (k : IsLimit Y γ v) : IsLimit Y γ (u + v) := fun _ p =>
  let ⟨a, h, l⟩ := h _ (half_pos p); let ⟨b, k, m⟩ := k _ (half_pos p)
  ⟨_, h.add k, fun x => by simp only [Pi.add_apply]; grw [add_sub_add_comm, abs_add_le, l, m]; linarith⟩

theorem sup (h : IsLimit Y γ u) (k : IsLimit Y γ v) : IsLimit Y γ (u ⊔ v) := fun _ p =>
  let ⟨_, h, l⟩ := h _ p; let ⟨_, k, m⟩ := k _ p
  ⟨_, h.sup k, fun x => (abs_max_sub_max_le_max ..).trans (max_le (l x) (m x))⟩

theorem limit (h : ∀ ε > (0 : ℝ), ∃ v, IsLimit Y γ v ∧ ∀ x, |u x - v x| ≤ ε * (γ x.1 + |x.2|)) : IsLimit Y γ u := fun _ p =>
  let ⟨a, h, l⟩ := h _ (half_pos p); let ⟨b, k, m⟩ := h _ (half_pos p)
  ⟨_, k, fun x => by grw [abs_sub_le _ (a x), l, m]; linarith⟩

theorem smul (z : ∀ p, 0 ≤ γ p) (h : IsLimit Y γ u) (p : 0 ≤ c) {m : ℝ} (one : 1 ≤ m) : IsLimit Y γ fun x => c * u (x.1, m * x.2) := fun ε _ => by
  obtain ⟨v, k, l⟩ := h (ε / ((c + 1) * m)) (by positivity)
  refine ⟨_, k.smul p m, fun x => ?_⟩
  rw [← mul_sub, abs_mul, abs_of_nonneg p]
  refine (mul_le_mul (lt_add_one c).le ((l (x.1, m * x.2)).trans (mul_le_mul_of_nonneg_left (add_le_add_left (le_mul_of_one_le_left (z x.1) one) _) (by positivity)))
    (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [abs_mul, abs_of_pos (one_pos.trans_le one)]; field_simp

variable (C : Closed Y γ) (h : IsLimit Y γ u)
include C h

end IsLimit

end FormsAsCovers.Infinity.True.Inverse

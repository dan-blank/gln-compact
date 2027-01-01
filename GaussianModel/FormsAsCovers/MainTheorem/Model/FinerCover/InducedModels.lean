import GaussianModel.FormsAsCovers.MainTheorem.Model.Defs
import GaussianModel.FormsAsCovers.ShtukaGraph.IntersectionNumbers

noncomputable section
namespace FormsAsCovers.Summit
open Grand Grand.Limit Filter Topology

variable {P P₀ Q Q₀ : Type} [Divisors P] [Divisors P₀] {d d₀ : ℕ} {j : Q → P} {u v w : P → ℝ}

abbrev Finer.induced [Nonempty Q] (j : Q → P) : Divisors Q where
  majorant q := majorant (j q)
  units := (units P).map (LinearMap.funLeft ℝ ℝ j)
  cone := {u | ∀ ε > 0, ∃ v : P → ℝ, IsConvex v ∧ ∀ q, |u q - v (j q)| ≤ ε * majorant (j q)}
  nonempty := ‹_›
  majorant_pos _ := majorant_pos _
  majorant_mem ε z := ⟨_, Divisors.majorant_mem, fun q => by simpa using (mul_pos z (majorant_pos (j q))).le⟩
  unit_mem := by rintro _ ⟨v, m, rfl⟩ ε z; exact ⟨v, Divisors.unit_mem m, fun q => by simpa using (mul_pos z (majorant_pos (j q))).le⟩
  exists_le {u} h := by
    obtain ⟨v, c, l⟩ := h 1 one_pos
    obtain ⟨M, k⟩ := Divisors.exists_le c
    exact ⟨M + 1, fun q => by linarith [l q, k (j q), abs_sub_abs_le_abs_sub (u q) (v (j q))]⟩
  add_mem {u u'} h k ε z := by
    obtain ⟨⟨v, a, x⟩, v', b, y⟩ := And.intro (h _ (half_pos z)) (k _ (half_pos z))
    exact ⟨_, Divisors.add_mem a b, fun q => by simp only [Pi.add_apply, add_sub_add_comm]; linarith [x q, y q, abs_add_le (u q - v (j q)) (u' q - v' (j q))]⟩
  smul_mem {u c} p h ε z := by
    obtain ⟨δ, o, l⟩ := exists_pos_mul_lt z c
    obtain ⟨v, a, x⟩ := h δ o
    refine ⟨_, Divisors.smul_mem p a, fun q => ?_⟩
    have := majorant_pos (j q)
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg p]
    grw [x, ← mul_assoc, l]
  sup_mem h k ε z := let ⟨_, a, x⟩ := h ε z; let ⟨_, b, y⟩ := k ε z; ⟨_, Divisors.sup_mem a b, fun q => (abs_max_sub_max_le_max ..).trans (max_le (x q) (y q))⟩
  limit_mem {u} h ε z := by
    obtain ⟨u', k, x⟩ := h _ (half_pos z)
    exact (k _ (half_pos z)).imp fun v => .imp_right fun y q => by linarith [x q, y q, abs_sub_le (u q) (u' q) (v (j q))]

structure Finer.Approaches (w : P → ℝ) (s : ℕ → P) (p : P) : Prop where
  lim ⦃u : P → ℝ⦄ : IsConvex u → Tendsto (u <| s ·) atTop (𝓝 (u p))
  weak : ∀ᶠ k in atTop, w (s k) ≤ 2 * w p

open Finer

structure AreDense [Divisors Q] (j : Q → P) (w : P → ℝ) : Prop where
  majorant_eq (q : Q) : majorant q = majorant (j q)
  mem_units (u : Q → ℝ) : u ∈ units Q ↔ ∃ v ∈ units P, v ∘ j = u
  convex_iff (u : Q → ℝ) : IsConvex u ↔ ∃ v, IsConvex v ∧ v ∘ j = u
  approach (p : P) : ∃ s : ℕ → Q, Approaches w (j ∘ s) p

variable [Divisors Q] [Divisors Q₀]

namespace AreDense
variable (h : AreDense j w)
include h

theorem le (a : IsConvex u) (b : IsConvex v) {ε : ℝ} (z : 0 ≤ ε) (l : ∀ q, u (j q) ≤ v (j q) + ε * w (j q)) (p) : u p ≤ v p + ε * (2 * w p) :=
  let ⟨s, t, k⟩ := h.approach p
  le_of_tendsto_of_tendsto (t a) ((t b).add_const _) (k.mono fun i k => (l (s i)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left k z)))

open Classical in
def ext (u : Q → ℝ) : P → ℝ := if c : IsConvex u then ((h.convex_iff u).1 c).choose else 0

end AreDense

end FormsAsCovers.Summit

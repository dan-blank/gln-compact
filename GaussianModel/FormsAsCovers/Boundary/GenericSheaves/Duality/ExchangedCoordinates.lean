import GaussianModel.FormsAsCovers.SheafTests.SumOverPatches

noncomputable section

namespace FormsAsCovers.Boundary.Long.Mirror

open FormsAsCovers.Tests Filter Topology Space Sheaves
open MvPolynomial (X C aeval)

variable {P Λ Λ' ι L : Type} [PseudoMetricSpace Λ] [PseudoMetricSpace Λ'] {k : ℕ} {Y : Space P} {e u u' D B : P → ℝ} {g : P → Λ} {g' : P → Λ'}
  {ζ ξ ζ' ξ' : Poly P} {r s : Λ → ℝ}

variable (Y e g) in
def Scales (r : Λ → ℝ) (ξ ζ : Poly P) : Prop := Y.Freezes e g ζ fun x => C (r x) * ξ

namespace Scales

theorem congr (h : Scales Y e g r ξ ζ) (a : ζ = ζ') (b : ∀ x, C (r x) * ξ = C (s x) * ξ') : Scales Y e g s ξ' ζ' := by simpa only [Scales, a, b] using h

theorem trans : Scales Y e g r ξ ζ → Scales Y e g s ξ' ξ → Scales Y e g (r * s) ξ' ζ
  | ⟨K, h⟩, ⟨K', h'⟩ => ⟨fun T => K T + |K' T|, fun ε p x => by
    obtain ⟨U, m, W, z, l⟩ := h ε p x
    obtain ⟨U', m', W', z', l'⟩ := h' (ε * (|r x| + 1)⁻¹) (by positivity) x
    refine ⟨_, inter_mem m m', W + C (r x * (|r x| + 1)⁻¹) * W', ?_, (l.and l').mono fun T l => ?_⟩
    · have sub {V ζ} (i : U ∩ U' ⊆ V) (z : ζ ∈ Y.null ((g ⁻¹' V).indicator e)) : ζ ∈ Y.null ((g ⁻¹' (U ∩ U')).indicator e) :=
        null_indicator z fun p q => ⟨(Set.indicator_of_mem (indicator_pos.1 q).1 _).le, i (indicator_pos.1 q).1⟩
      convert add_mem (sub Set.inter_subset_left z) (Ideal.mul_mem_left _ (C (r x)) (sub Set.inter_subset_right z')) using 1
      simp only [Pi.mul_apply, map_mul]; ring
    rw [map_add, map_mul, MvPolynomial.aeval_C]
    refine l.1.add (((normLE_const _).mul l.2).mono ?_)
    grw [le_abs_self (K' T), abs_mul, abs_inv, abs_of_pos (a := |r x| + 1) (by positivity), mul_inv_le_one_of_le₀ (by simp) (by positivity), one_mul]⟩

theorem mul (h : Scales Y e g r ξ ζ) (h' : Scales Y e g s ξ' ζ') : Scales Y e g (r * s) (ξ * ξ') (ζ * ζ') :=
  trans (ξ := ξ * ζ') (by simpa only [Scales, mul_assoc] using Freezes.mul h ζ') (by simpa only [Scales, mul_assoc, mul_comm ξ] using Freezes.mul h' ξ)

theorem add (h : Scales Y e g r ξ ζ) (h' : Scales Y e g r ξ' ζ') : Scales Y e g r (ξ + ξ') (ζ + ζ') := by simpa only [Scales, mul_add] using Freezes.add h h'

theorem pow (h : Scales Y e g r ξ ζ) : ∀ k : ℕ, Scales Y e g (r ^ k) (ξ ^ k) (ζ ^ k)
  | 0 => by simpa [Scales] using Freezes.const
  | k + 1 => by simpa only [pow_succ] using (h.pow k).mul h

end Scales

structure Within (π : Patch Y k Λ) (D : P → ℝ) : Prop where
  div : D ∈ Y.Div
  nonneg : 0 ≤ D
  le : D ≤ π.e

theorem Within.isFrame {π : Patch Y k Λ} {a : Fin k → P → ℝ} (h : Within π D) (f : Y.IsFrame π.e a) : Y.IsFrame D (a · ⊓ D) where
  div i := inf_div (f.div i) h.div
  nonneg i p := le_min (f.nonneg i p) (h.nonneg p)
  le _ _ := min_le_right ..
  zero p := (f.zero p).imp fun _ e => by simpa [e] using h.nonneg p
  flat i j := (f.flat i j).imp fun _ => .imp_right fun e p m => by
    obtain ⟨x, y⟩ : a i p < D p ∧ a j p < D p := by simpa using m
    simpa [x.le, y.le] using e ⟨x.trans_le (h.le p), y.trans_le (h.le p)⟩

def Within.patch {π : Patch Y k Λ} (h : Within π D) : Patch Y k Λ where
  e := D
  label := π.label
  a := (π.a · ⊓ D)
  b := (π.b · ⊓ D)
  main := 0
  two_le := π.two_le
  isLabel := ⟨h.div, h.nonneg, π.isLabel.compact.imp fun _ => .imp_right fun m p q => m p (q.trans_le (h.le p)),
    fun d ⟨c, o, l⟩ => π.isLabel.weighs d ⟨c, o, fun p => by grw [l, h.le p]⟩⟩
  left := h.isFrame π.left
  right := h.isFrame π.right
  twice p j _ l := (l.not_ge (add_nonneg ((h.isFrame π.left).nonneg j p) ((h.isFrame π.right).nonneg j p))).elim

end FormsAsCovers.Boundary.Long.Mirror

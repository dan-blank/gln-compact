import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace IsogenyEstimate.V.VeluTranslates

open Polynomial

noncomputable section

section Alg

universe u

variable {Om : Type u} [Field Om]

theorem am_inj : Function.Injective (algebraMap Om[X] (RatFunc Om)) :=
  IsFractionRing.injective Om[X] (RatFunc Om)

theorem am_ne {q : Om[X]} (hq : q ≠ 0) : algebraMap Om[X] (RatFunc Om) q ≠ 0 :=
  RatFunc.algebraMap_ne_zero hq

theorem num_mul_eq (p q : Om[X]) (hq : q ≠ 0) :
    p * (algebraMap Om[X] (RatFunc Om) p / algebraMap Om[X] (RatFunc Om) q).denom =
      (algebraMap Om[X] (RatFunc Om) p / algebraMap Om[X] (RatFunc Om) q).num * q := by
  set z := algebraMap Om[X] (RatFunc Om) p / algebraMap Om[X] (RatFunc Om) q with hz
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have e : algebraMap Om[X] (RatFunc Om) z.num / algebraMap Om[X] (RatFunc Om) z.denom = z :=
    RatFunc.num_div_denom z
  rw [hz, div_eq_div_iff (am_ne hd) (am_ne hq)] at e
  apply am_inj
  simp only [map_mul]
  linear_combination -e

theorem ratFuncDeriv_div (p q : Om[X]) (hq : q ≠ 0) :
    ratFuncDeriv (algebraMap Om[X] (RatFunc Om) p / algebraMap Om[X] (RatFunc Om) q) =
      algebraMap Om[X] (RatFunc Om) (derivative p * q - p * derivative q) /
        algebraMap Om[X] (RatFunc Om) q ^ 2 := by
  have h1 := num_mul_eq p q hq
  set z := algebraMap Om[X] (RatFunc Om) p / algebraMap Om[X] (RatFunc Om) q with hz
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have h2 := congrArg derivative h1
  simp only [derivative_mul] at h2
  have H1 := congrArg (algebraMap Om[X] (RatFunc Om)) h1
  have H2 := congrArg (algebraMap Om[X] (RatFunc Om)) h2
  simp only [map_mul, map_add] at H1 H2
  unfold ratFuncDeriv
  rw [div_eq_div_iff (pow_ne_zero 2 (am_ne hd)) (pow_ne_zero 2 (am_ne hq))]
  simp only [map_sub, map_mul]
  linear_combination (-(algebraMap Om[X] (RatFunc Om) z.denom * algebraMap Om[X] (RatFunc Om) q)) * H2 +
    (algebraMap Om[X] (RatFunc Om) (derivative z.denom) * algebraMap Om[X] (RatFunc Om) q +
      algebraMap Om[X] (RatFunc Om) (derivative q) * algebraMap Om[X] (RatFunc Om) z.denom) * H1

theorem eval_div_of_ne {L : Type u} [Field L] (φ : Om →+* L) (a : L) (p q : Om[X])
    (hq : q.eval₂ φ a ≠ 0) :
    RatFunc.eval φ a (algebraMap Om[X] (RatFunc Om) p / algebraMap Om[X] (RatFunc Om) q) =
      p.eval₂ φ a / q.eval₂ φ a := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have h1 := num_mul_eq p q hq0
  set z := algebraMap Om[X] (RatFunc Om) p / algebraMap Om[X] (RatFunc Om) q with hz
  have e := congrArg (eval₂ φ a) h1
  simp only [eval₂_mul] at e
  have hden : z.denom.eval₂ φ a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at e
    have hn : z.num.eval₂ φ a = 0 := by
      rcases mul_eq_zero.mp e.symm with h | h
      · exact h
      · exact absurd h hq
    obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom z
    have := congrArg (eval₂ φ a) huv
    simp [eval₂_mul, eval₂_add, h0, hn] at this
  unfold RatFunc.eval
  rw [div_eq_div_iff hden hq]
  linear_combination -e

def RepAt {L : Type u} [Field L] (φ : Om →+* L) (a : L) (z : RatFunc Om) (v w : L) : Prop :=
  ∃ p q : Om[X], q.eval₂ φ a ≠ 0 ∧
    z = algebraMap Om[X] (RatFunc Om) p / algebraMap Om[X] (RatFunc Om) q ∧
    v = p.eval₂ φ a / q.eval₂ φ a ∧
    w = (derivative p * q - p * derivative q).eval₂ φ a / q.eval₂ φ a ^ 2

theorem RepAt.eval_eq {L : Type u} [Field L] {φ : Om →+* L} {a : L} {z : RatFunc Om} {v w : L}
    (h : RepAt φ a z v w) : RatFunc.eval φ a z = v ∧ RatFunc.eval φ a (ratFuncDeriv z) = w := by
  obtain ⟨p, q, hq, rfl, rfl, rfl⟩ := h
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  refine ⟨eval_div_of_ne φ a p q hq, ?_⟩
  rw [ratFuncDeriv_div p q hq0, ← map_pow, eval_div_of_ne φ a _ _ (by rw [eval₂_pow]; exact pow_ne_zero 2 hq),
    eval₂_pow]

end Alg

end

end IsogenyEstimate.V.VeluTranslates

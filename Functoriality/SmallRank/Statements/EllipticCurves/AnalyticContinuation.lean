import Mathlib

namespace EllipticCompletedLFunction

open Complex NumberField

noncomputable def gammaFactor (n : ℕ) (s : ℂ) : ℂ :=
  ((2 * (Real.pi : ℂ)) ^ (-s) * Gamma s) ^ n

noncomputable def completed (A : ℝ) (n : ℕ) (L : ℂ → ℂ) (s : ℂ) : ℂ :=
  (A : ℂ) ^ (s / 2) * gammaFactor n s * L s

def OffPoles (s : ℂ) : Prop := ∀ m : ℕ, s ≠ -(m : ℂ)

def IsEntireExtension {F : Type} [Field F] [NumberField F] (E : WeierstrassCurve F)
    (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧
    ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable ((↑) ∘ E.LFunction) s ∧ L s = E.LSeries s

def IsCompletion (A : ℝ) (n : ℕ) (w : ℂ) (L Λ : ℂ → ℂ) : Prop :=
  Differentiable ℂ Λ ∧ (∀ s : ℂ, OffPoles s → Λ s = completed A n L s) ∧
    ∀ s : ℂ, Λ s = w * Λ (2 - s)

theorem entire_eq_of_halfPlane {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h : ∀ s : ℂ, 3 / 2 < s.re → f s = g s) : f = g := by
  have hfa : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have hga : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.analyticAt z
  refine hfa.eq_of_eventuallyEq hga (z₀ := 2) ?_
  have ho : IsOpen {s : ℂ | 3 / 2 < s.re} := isOpen_lt continuous_const continuous_re
  filter_upwards [ho.mem_nhds (by norm_num : (2 : ℂ) ∈ {s : ℂ | 3 / 2 < s.re})] with s hs
  exact h s hs

theorem IsEntireExtension.unique {F : Type} [Field F] [NumberField F]
    {E : WeierstrassCurve F} {L L' : ℂ → ℂ} (h : IsEntireExtension E L)
    (h' : IsEntireExtension E L') : L = L' :=
  entire_eq_of_halfPlane h.1 h'.1 fun s hs => ((h.2 s hs).2).trans ((h'.2 s hs).2).symm

theorem offPoles_of_re_pos {s : ℂ} (hs : 0 < s.re) : OffPoles s := by
  intro m hm
  have := congrArg re hm
  simp only [neg_re, natCast_re] at this
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem IsCompletion.unique {A : ℝ} {n : ℕ} {w w' : ℂ} {L Λ Λ' : ℂ → ℂ}
    (h : IsCompletion A n w L Λ) (h' : IsCompletion A n w' L Λ') : Λ = Λ' :=
  entire_eq_of_halfPlane h.1 h'.1 fun s hs => by
    have hp := offPoles_of_re_pos (show 0 < s.re by linarith)
    rw [h.2.1 s hp, h'.2.1 s hp]

end EllipticCompletedLFunction

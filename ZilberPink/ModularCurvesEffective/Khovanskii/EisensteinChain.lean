import Mathlib
import ZilberPink.ModularCurvesEffective.Khovanskii.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K

open Metric Set Module

noncomputable section

namespace J2

section basic
variable {X : Type} {C : KhovanskiiChain X}

theorem cst (d : ℕ) (c : ℝ) : Pol C d (fun _ => c) := (Pol.const c).mono (Nat.zero_le d)

theorem eqv {d : ℕ} {f g : X → ℝ} (h : ∀ x, g x = f x) (hf : Pol C d f) : Pol C d g :=
  hf.congr (fun x _ => h x)

theorem chainPolynomial_const_mul₂ {d : ℕ} {f : X → ℝ} (c : ℝ) (hf : Pol C d f) : Pol C d (fun x => c * f x) :=
  ((Pol.const c).mul hf).mono (by omega)

theorem sub {d : ℕ} {f g : X → ℝ} (hf : Pol C d f) (hg : Pol C d g) : Pol C d (fun x => f x - g x) :=
  eqv (fun x => by ring) (hf.add (chainPolynomial_const_mul₂ (-1) hg))

theorem isChainPolynomialMap_complex_iff_re_im {d : ℕ} {f : X → ℂ} :
    IsChainPolynomialMap C d f ↔ Pol C d (fun x => (f x).re) ∧ Pol C d (fun x => (f x).im) := by
  refine ⟨fun h => ⟨h Complex.reCLM, h Complex.imCLM⟩, fun h l => ?_⟩
  refine eqv (fun x => ?_) ((chainPolynomial_const_mul₂ (l 1) h.1).add (chainPolynomial_const_mul₂ (l Complex.I) h.2))
  have e : f x = (f x).re • (1 : ℂ) + (f x).im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem up {D : KhovanskiiChain X} (hU : D.U ⊆ C.U) (hG : C.G ⊆ D.G) {d : ℕ} {f : X → ℝ} (hf : Pol C d f) :
    Pol D d f := by
  induction hf with
  | const c => exact Pol.const c
  | gen hg => exact Pol.gen (hG hg)
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | mul _ _ ih1 ih2 => exact ih1.mul ih2
  | mono h _ ih => exact ih.mono h
  | congr h _ ih => exact ih.congr fun x hx => h x (hU hx)

end basic

def EisensteinInvariantsChain (U : Set ℂ) : KhovanskiiChain ℂ :=
  ⟨U, {fun z => (g3 z).re, fun z => (g3 z).im, fun z => (g2 z).re, fun z => (g2 z).im}⟩

theorem p2 (U : Set ℂ) : IsChainPolynomialMap (EisensteinInvariantsChain U) 1 g2 :=
  isChainPolynomialMap_complex_iff_re_im.2 ⟨Pol.gen (by simp [EisensteinInvariantsChain]), Pol.gen (by simp [EisensteinInvariantsChain])⟩

end J2

end

end ModularCurvesEffective.K

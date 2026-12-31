import Mathlib
import ZilberPink.ModularEffective.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective

namespace PwP

open MvPolynomial KhovanskiiBound Filter Topology

noncomputable section

variable {ι : Type}

structure IsGradedFunctionFamily (V : ℕ → Submodule ℝ (Fn ι)) : Prop where
  one : ∀ d, (1 : Fn ι) ∈ V d
  mono : ∀ {d e : ℕ}, d ≤ e → V d ≤ V e
  mul : ∀ {d e : ℕ} {f g : Fn ι}, f ∈ V d → g ∈ V e → f * g ∈ V (d + e)

variable {V : ℕ → Submodule ℝ (Fn ι)}

theorem IsGradedFunctionFamily.const (hV : IsGradedFunctionFamily V) (d : ℕ) (c : ℝ) : (fun _ : ι → ℝ => c) ∈ V d := by
  convert (V d).smul_mem c (hV.one d) using 1
  funext x; simp

def HasReImIn (V : ℕ → Submodule ℝ (Fn ι)) (d : ℕ) (F : (ι → ℝ) → ℂ) : Prop :=
  (fun x => (F x).re) ∈ V d ∧ (fun x => (F x).im) ∈ V d

theorem HasReImIn.const (hV : IsGradedFunctionFamily V) (d : ℕ) (c : ℂ) : HasReImIn V d (fun _ => c) := ⟨hV.const d c.re, hV.const d c.im⟩

theorem HasReImIn.mul (hV : IsGradedFunctionFamily V) {d e : ℕ} {F G : (ι → ℝ) → ℂ} (hF : HasReImIn V d F) (hG : HasReImIn V e G) :
    HasReImIn V (d + e) (fun x => F x * G x) :=
  ⟨by convert (V (d + e)).sub_mem (hV.mul hF.1 hG.1) (hV.mul hF.2 hG.2) using 1 <;> funext x <;> simp,
   by convert (V (d + e)).add_mem (hV.mul hF.1 hG.2) (hV.mul hF.2 hG.1) using 1 <;> funext x <;> simp⟩

theorem HasReImIn.pow (hV : IsGradedFunctionFamily V) {d : ℕ} {F : (ι → ℝ) → ℂ} (hF : HasReImIn V d F) (m : ℕ) :
    HasReImIn V (d * m) (fun x => F x ^ m) := by
  induction m with
  | zero => simpa using HasReImIn.const hV 0 1
  | succ m ih =>
    simp only [pow_succ]
    rw [Nat.mul_succ]
    exact HasReImIn.mul hV ih hF

end

end PwP

end ModularEffective

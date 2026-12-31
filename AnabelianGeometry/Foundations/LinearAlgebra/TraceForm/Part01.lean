import Mathlib
import AnabelianGeometry.Foundations.LinearAlgebra.TraceForm.NilpotentOfTraceZero

noncomputable section

namespace PadicSections.G.RegularTraceForm

variable {A : Type} [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A]

def regularTrace₂ (x : A) : ℚ := LinearMap.trace ℚ A (LinearMap.mulLeft ℚ x)

lemma regularTrace₂_add (x y : A) : regularTrace₂ (x + y) = regularTrace₂ x + regularTrace₂ y := by
  have e : LinearMap.mulLeft ℚ (x + y) = LinearMap.mulLeft ℚ x + LinearMap.mulLeft ℚ y := by
    ext z; simp [add_mul]
  simp only [regularTrace₂, e, map_add]

lemma regularTrace₂_smul (c : ℚ) (x : A) : regularTrace₂ (c • x) = c * regularTrace₂ x := by
  have e : LinearMap.mulLeft ℚ (c • x) = c • LinearMap.mulLeft ℚ x := by
    ext z; simp
  simp only [regularTrace₂, e, map_smul, smul_eq_mul]

lemma regularTrace₂_comm (x y : A) : regularTrace₂ (x * y) = regularTrace₂ (y * x) := by
  simp only [regularTrace₂, LinearMap.mulLeft_mul]
  exact LinearMap.trace_mul_comm ℚ _ _

def regularTraceForm₂ : LinearMap.BilinForm ℚ A :=
  LinearMap.mk₂ ℚ (fun x y => regularTrace₂ (x * y))
    (fun x y z => by rw [add_mul, regularTrace₂_add])
    (fun c x y => by rw [smul_mul_assoc, regularTrace₂_smul, smul_eq_mul])
    (fun x y z => by rw [mul_add, regularTrace₂_add])
    (fun c x y => by rw [mul_smul_comm, regularTrace₂_smul, smul_eq_mul])

lemma regularTraceForm₂_apply (x y : A) : regularTraceForm₂ x y = regularTrace₂ (x * y) := rfl

lemma isNilpotent_of_regularTrace_mul_eq_zero (x : A) (hx : ∀ y, regularTrace₂ (x * y) = 0) : IsNilpotent x := by
  have h : IsNilpotent (LinearMap.mulLeft ℚ x) := by
    apply PadicSections.G.NilpotentOfTracePowersZero.isNilpotent_of_trace_pow_eq_zero₄
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [LinearMap.pow_mulLeft, pow_succ']
    exact hx _
  obtain ⟨N, hN⟩ := h
  refine ⟨N, ?_⟩
  have := congrArg (fun g : Module.End ℚ A => g 1) hN
  simpa [LinearMap.pow_mulLeft] using this

end PadicSections.G.RegularTraceForm

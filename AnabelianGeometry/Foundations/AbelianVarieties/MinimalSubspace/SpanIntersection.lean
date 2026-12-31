import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.SpanFieldIntersection

variable {K Ω X : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem smul_fun_apply (L : IntermediateField K Ω) (a : L) (f : X → Ω) (x : X) :
    (a • f) x = (a : Ω) * f x := rfl

theorem span_le_field (L0 L : IntermediateField K Ω) (hle : L0 ≤ L) (s : Set Ω) (hs : s ⊆ L) :
    ∀ w ∈ Submodule.span L0 s, w ∈ L := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem x hx => exact hs hx
  | zero => exact L.zero_mem
  | add x y _ _ hx hy => exact L.add_mem hx hy
  | smul a x _ hx =>
    rw [Algebra.smul_def]
    exact L.mul_mem (hle a.2) hx

end PadicSections.G.SpanFieldIntersection

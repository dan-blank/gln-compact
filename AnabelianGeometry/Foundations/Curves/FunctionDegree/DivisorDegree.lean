import Mathlib
import AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisor

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem exists_pole_of_not_isAlgebraic (hL0 : Module.finrank K (LSp (0 : HDiv K F)) = 1) {f : F}
    (hf : ¬ IsAlgebraic K f) : ∃ V : HPlace K F, 1 < V.1.valuation f := by
  by_contra h
  push_neg at h
  have hin : ∀ x : F, (∀ V : HPlace K F, V.1.valuation x ≤ 1) → x ∈ LSp (0 : HDiv K F) := by
    intro x hx
    apply Submodule.subset_span
    intro V t _
    simpa using hx V
  have h1 : (1 : F) ∈ LSp (0 : HDiv K F) := hin 1 (fun V => by simp)
  have hf1 : f ∈ LSp (0 : HDiv K F) := hin f h
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, h1⟩ : LSp (0 : HDiv K F))
    (by intro h0; exact one_ne_zero (congrArg Subtype.val h0))).1 hL0 ⟨f, hf1⟩
  have hc' : c • (1 : F) = f := congrArg Subtype.val hc
  apply hf
  rw [← hc', Algebra.smul_def, mul_one]
  exact isAlgebraic_algebraMap c

theorem divisor_deg_single₇ (V : HPlace K F) (n : ℤ) : HDiv.deg (Finsupp.single V n : HDiv K F) = n * V.deg := by
  unfold HDiv.deg
  exact Finsupp.sum_single_index (zero_mul _)

end UltralimitFunctionField
end G
end PadicSections

import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.IdeleRepresentative
import AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.DegreeBound

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]
theorem divisor_deg_sub₅ (D E : B.HDiv ka K) : (D - E).deg = D.deg - E.deg :=
  (B.degHom ka K).map_sub D E

theorem divisor_deg_single₄ (x : B.HPlace ka K) (n : ℤ) :
    B.HDiv.deg (Finsupp.single x n : B.HDiv ka K) = n * (x.deg : ℤ) := by
  unfold B.HDiv.deg
  rw [Finsupp.sum_single_index (by simp)]

end FunctionFieldLFunctionRoots
end G
end PadicSections

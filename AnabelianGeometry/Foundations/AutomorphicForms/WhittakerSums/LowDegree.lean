import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.ClassInvariance
import AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.IdeleRepresentative

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem deg_nonneg_of_effective₃ {E : B.HDiv ka K} (h : 0 ≤ E) : 0 ≤ E.deg := by
  unfold B.HDiv.deg Finsupp.sum
  exact Finset.sum_nonneg fun V _ => mul_nonneg (h V) (Nat.cast_nonneg _)

theorem deg_sub_eq_deg_sub_deg (D E : B.HDiv ka K) : (D - E).deg = D.deg - E.deg :=
  (B.degHom ka K).map_sub D E

end FunctionFieldLFunctionRoots
end G
end PadicSections

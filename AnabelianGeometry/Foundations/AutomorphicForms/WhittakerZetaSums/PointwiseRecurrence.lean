import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Statement
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.DimensionDrop

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem hDiv_deg_single (v : B.HPlace ka K) (k : ℤ) : B.HDiv.deg (Finsupp.single v k) = k * v.deg := by
  unfold B.HDiv.deg
  rw [Finsupp.sum_single_index (by simp)]

end FunctionFieldLFunctionRoots
end G
end PadicSections

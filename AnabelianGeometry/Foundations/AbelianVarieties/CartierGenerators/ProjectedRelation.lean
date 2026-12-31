import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.SpecialGenerator

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem intermediateField_smul_eq_mul (M : IntermediateField K Ω) (m : M) (y : Ω) : m • y = (m : Ω) * y := by
  rw [Algebra.smul_def]; rfl

end

end PadicSections.G.Mv

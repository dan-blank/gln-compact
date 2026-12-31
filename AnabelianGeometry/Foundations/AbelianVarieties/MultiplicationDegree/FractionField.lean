import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.GradedSubalgebra

noncomputable section

open Classical Polynomial

namespace PadicSections.G.PolynomialSubringFractions

open PadicSections.G.GradedPolynomialSubring

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (E1 : IntermediateField F Ω)

instance faithful_PS {r : ℕ} (ye : Fin (r + 1) → E1) :
    FaithfulSMul (PS E1 ye) (FractionRing E1[X]) := by
  rw [faithfulSMul_iff_algebraMap_injective]
  have h1 : Function.Injective (algebraMap E1[X] (FractionRing E1[X])) :=
    IsFractionRing.injective _ _
  have h2 : Function.Injective (PS E1 ye).val := Subtype.val_injective
  exact h1.comp h2

end PadicSections.G.PolynomialSubringFractions

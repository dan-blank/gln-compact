import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NumberField.AdelicBox
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NumberField.AdelicLevel
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NumberField.AdelicCentre
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AutomorphicForm.SiegelCoordinates
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AutomorphicForm.ConstantTerm
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.LocalHecke.SmoothVectors
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AutomorphicForm.HeckeEigensystem
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.LocalHecke.HeckePair


open IsDedekindDomain NumberField MeasureTheory Matrix
open NumberField.AdelicHaar NumberField.AdelicLevel NumberField.AdelicBox
open AutomorphicForm

noncomputable section

namespace AutomorphicForm

variable (F : Type) [Field F] [NumberField F]

open scoped nonZeroDivisors in

noncomputable def finIdeleExponentAt (v : HeightOneSpectrum (𝓞 F))
    (δ : (FiniteAdeleRing (𝓞 F) F)ˣ) : ℤ :=
  -WithZero.log (Valued.v ((δ : FiniteAdeleRing (𝓞 F) F) v))

@[simp] theorem finIdeleExponentAt_one (v : HeightOneSpectrum (𝓞 F)) :
    finIdeleExponentAt F v 1 = 0 := by
  unfold finIdeleExponentAt
  rw [Units.val_one, coe_one_apply, map_one, WithZero.log_one, neg_zero]

def classSq : ClassGroup (𝓞 F) →* ClassGroup (𝓞 F) := powMonoidHom 2

omit [NumberField F] in
@[simp] theorem classSq_apply (C : ClassGroup (𝓞 F)) : classSq F C = C ^ 2 := rfl

end AutomorphicForm

end

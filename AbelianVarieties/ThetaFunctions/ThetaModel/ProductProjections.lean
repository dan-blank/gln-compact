import AbelianVarieties.ThetaFunctions.ThetaModels.ComplexLinearHom
import AbelianVarieties.ThetaFunctions.ThetaModels.Products
import AbelianVarieties.ThetaFunctions.Exponential.EtaleChart

open Module Matrix AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels
open Five
open scoped InnerProductSpace
noncomputable section
namespace ThetaUniformization

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : Fld} [NumberField M] {e : Qb →+* ℂ} {ε : ℚ → Qb}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → Type} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)] {W : ∀ i, Matrix (m i) (m i) ℂ}

set_option linter.unusedSectionVars false

theorem prj_U (y : ∀ i, RationalVectorPair (m i) →ₗ[ℚ] RationalVectorPair (m i)) (i a) : prj i (sigmaSumMap y a) = y i (prj i a) := rfl

end

end ThetaUniformization

end

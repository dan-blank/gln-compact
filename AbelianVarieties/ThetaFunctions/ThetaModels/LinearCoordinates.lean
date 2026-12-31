import AbelianVarieties.ThetaFunctions.ThetaModels.ComplexLinearHom
import AbelianVarieties.ThetaFunctions.ThetaModels.SymplecticExtension

namespace ConjugateThetaModels

open Five ThetaAlgebraization AnalyticThetaSeries.K Matrix
set_option linter.unusedSectionVars false
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {M : Fld} [NumberField M]
  {E : ℚ → Qb} {θ : RationalVectorPair n → Qb} {Φ : Gal M →* AddMonoid.End (RationalVectorPair n ⧸ ThetaAlgebraization.IntegralVectors₂ n)} {θ' : RationalVectorPair n' → Qb}
  {Φ' : Gal M →* AddMonoid.End (RationalVectorPair n' ⧸ ThetaAlgebraization.IntegralVectors₂ n')} {e : Qb →+* ℂ} {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}
section
omit [DecidableEq n] [DecidableEq n']

noncomputable def ratVectorInclusion : RationalVectorPair n →ₗ[ℚ] V n := (AddMonoidHom.mk' re re_add_ratVector).toRatLinearMap

end

variable {P : V n ≃ₗ[ℝ] (n → ℂ)} {J : V n →ₗ[ℝ] V n} {j : (ℝ →ₗ[ℚ] ℚ) → RationalVectorPair n →ₗ[ℚ] RationalVectorPair n}
  {P' : V n' ≃ₗ[ℝ] (n' → ℂ)} {J' : V n' →ₗ[ℝ] V n'} {j' : (ℝ →ₗ[ℚ] ℚ) → RationalVectorPair n' →ₗ[ℚ] RationalVectorPair n'}

end ConjugateThetaModels

import AbelianVarieties.ThetaFunctions.EmbeddedTorus.TorsionAction
import AbelianVarieties.ThetaFunctions.ThetaModels.ComplexLinearHom

namespace ConjugateThetaModels

open Five TorusPolarisation ThetaAlgebraization AnalyticThetaSeries.K Matrix
open ThetaGeometricPoints NumberField Height

structure Iso {n n' ι : Type} [Fintype n] [Fintype n'] [Fintype ι] (Ω : Matrix n n ℂ)
    (Ω' : Matrix n' n' ℂ) (φ : ι → RationalVectorPair n →ₗ[ℚ] RationalVectorPair n') (N : ℕ) : Prop where
  lin : ∀ i, Lin₂ Ω Ω' (φ i)
  sum : ∀ a b, ∑ i, sy (φ i a) (φ i b) = sy a b
  ne : N ≠ 0
  den : ∀ i, ∀ a ∈ ThetaAlgebraization.IntegralVectors₂ n, N • φ i a ∈ ThetaAlgebraization.IntegralVectors₂ n'

variable {k M : Fld} {e : Qb →+* ℂ} {E : ℚ → Qb}
end ConjugateThetaModels

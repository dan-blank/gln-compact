import AbelianVarieties.ThetaFunctions.ThetaModels.IsometryDefs
import AbelianVarieties.ThetaFunctions.Uniformization.LevelEightFixer

open Five ThetaGeometricPoints TorusPolarisation.T AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix Module
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K M L : Fld} [NumberField K] [NumberField M] [NumberField L] {A : AbVar K} {e : Qb →+* ℂ}
  {ε : ℚ → Qb} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → RationalVectorPair n →ₗ[ℚ] RationalVectorPair (Fin g)}

structure PrincipalTorusUnderPower (X : Ab M e ε (Fin g)) (π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A) (W : Matrix n n ℂ)
    (φ : ι → RationalVectorPair n →ₗ[ℚ] RationalVectorPair (Fin g)) (l : ℕ) : Prop where
  bg : QuotientThetaModel A X π
  sg : InSiegelHalfSpace₂ W
  iso : Iso W X.Ω φ l
  onto : ∀ x : ι → RationalVectorPair (Fin g), ∃ a, ∀ i, φ i a = x i
  low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ ThetaAlgebraization.IntegralVectors₂ n
  up : ∀ a ∈ ThetaAlgebraization.IntegralVectors₂ n, ∀ i, π (l • φ i a) = 0

def IsIdentityModEight (ε : ℚ → Qb) (π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A) (φ : ι → RationalVectorPair n →ₗ[ℚ] RationalVectorPair (Fin g)) (γ : Gal K) :
    Prop :=
  FixesLevelEight A ε γ ∧ ∃ c : ℕ, c ≠ 0 ∧ ∀ (N : ℕ) (U : RationalVectorPair (Fin g) →ₗ[ℚ] RationalVectorPair (Fin g)), c ∣ N →
    (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (sy a b)) = ε (sy (U a) (U b))) →
    ∃ U' : RationalVectorPair n →ₗ[ℚ] RationalVectorPair n, (∀ i a, φ i (U' a) = U (φ i a)) ∧
      ∀ a, 8 • a ∈ ThetaAlgebraization.IntegralVectors₂ n → U' a - a ∈ ThetaAlgebraization.IntegralVectors₂ n

end ThetaUniformization.UniformizationLemmas

end

import AbelianVarieties.ThetaFunctions.ThetaModels.SelfDualLattice
import AbelianVarieties.ThetaFunctions.Exponential.EtaleChart
import AbelianVarieties.ThetaFunctions.ThetaSeries.QuasiPeriods
import AbelianVarieties.ThetaFunctions.ThetaModels.Products

open Five ThetaGeometricPoints AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix Module
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K M : Fld} {A B C : AbVar K} {e : Qb →+* ℂ} {ε : ℚ → Qb} {g : ℕ} {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A}
variable {n : Type} [Fintype n] [DecidableEq n]

abbrev EightfoldIndex (n : Type) : Type := Σ _ : Fin 8, n

def IsInDualLattice (L : AddSubgroup (RationalVectorPair n)) (a : RationalVectorPair n) : Prop := ∀ b ∈ L, ∃ z : ℤ, sy a b = z

structure ZarhinCoordinates (L : AddSubgroup (RationalVectorPair n)) (T : RationalVectorPair (EightfoldIndex n) ≃ₗ[ℚ] RationalVectorPair (EightfoldIndex n)) (l : ℕ) : Prop where
  sp : ∀ a b, sy (T a) (T b) = sy a b
  ne : l ≠ 0
  low : ∀ a, (∀ i, prj i (T a) ∈ L) → a ∈ IntegralVectors₂ _
  up : ∀ a ∈ IntegralVectors₂ _, ∀ i, l • prj i (T a) ∈ L
  keep : ∀ y : RationalVectorPair n →ₗ[ℚ] RationalVectorPair n, (∀ a ∈ L, y a ∈ L) → (∀ a, IsInDualLattice L a → IsInDualLattice L (y a)) →
    ∀ a ∈ IntegralVectors₂ _, T.symm (sigmaSumMap (fun _ : Fin 8 => y) (T a)) ∈ IntegralVectors₂ _

end ThetaUniformization.UniformizationLemmas

end

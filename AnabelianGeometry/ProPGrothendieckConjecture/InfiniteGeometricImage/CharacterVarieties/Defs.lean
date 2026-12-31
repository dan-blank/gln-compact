import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.SemilinearStatements

noncomputable section
namespace ProPGrothendieck.CharacterVariety
open Module AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MultivariableSenOperator.Stmt
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open AbsoluteGrothendieck.SurfaceGroupFreeCover (cor IsCofinalOpenNormalTower IndexPCharacterChain)
open AbsoluteGrothendieck.UniformWeights (IsProPSurfaceQuotient)
open AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP (IsIndexPKernel)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] (U : Subgroup G)
abbrev IsOpenSubgroup₂ : Prop := IsOpen (U : Set G)
def kernelOfForms : Subgroup G := .closure {y ∈ U | ∀ l : G → ℤ_[p], IsZeroExtendedHom U l → l y = 0}
variable {p}
def IsAbelianQuotientCoordinates {h : ℕ} (ab : G → Fin h → ℤ_[p]) : Prop := IsOpenSubgroup₂ U ∧ IsZeroExtendedHom U ab ∧ ∀ a, ∃ y ∈ U, ab y = a
def IsFullHomologyCoordinates {h : ℕ} (ab : G → Fin h → ℤ_[p]) : Prop := IsAbelianQuotientCoordinates U ab ∧ ∀ y ∈ U, ab y = 0 → y ∈ kernelOfForms p U
variable (η : Subgroup G → G → G → ℚ_[p])
variable {h : ℕ} (ab : G → Fin h → ℤ_[p])
variable (p G)
end
structure SurfaceGroupQuotient (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] where
  Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p
  π : Y.Q →* G
  c : Continuous π
  s : Function.Surjective π
  I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]
  pa : SO.A.B.IsDualityPairingFamily I
  nz : ∃ (l m : G → ℤ_[p]) (z : _), IsZeroExtendedHom ⊤ l ∧ IsZeroExtendedHom ⊤ m ∧ I ⊤ z = l ∘ π ∧ m (π z) ≠ 0
  li : HasLinearBettiGrowth p G
section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] (A : SurfaceGroupQuotient p G)
def SurfaceGroupQuotient.J (U : Subgroup A.Y.Q) (y z : A.Y.Q) : ℚ_[p] := if y ∈ U then A.I U y z else 0
end
end ProPGrothendieck.CharacterVariety

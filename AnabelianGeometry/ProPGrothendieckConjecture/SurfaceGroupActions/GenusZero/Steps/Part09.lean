import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicCurveGroup
import AnabelianGeometry.ProPGrothendieckConjecture.GenusZeroStatement
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.BasePoint
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.FunctionCoefficients
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.IntegralSeries
import AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SurfaceOpenSubgroups
import AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SchreierFormula
import AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.ReductionToCurves
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.DiscreteValuationCase
import AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.DecompositionGroup
import AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.PlacesOverRationalPoint
import AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.CharacterTrivialOnInertia
import AnabelianGeometry.ProPGrothendieckConjecture.LineCharacters.PlacesOfLine
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part07
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.Main
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.NumberFieldCase

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Unique σ]
theorem norm_prime_pow_div_factorial_le_one₂ (k : ℕ) : ‖(p : ℂ_[p]) ^ k / k.factorial‖ ≤ 1 := by
  have h : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), ← map_pow, ← map_div₀, norm_algebraMap', norm_div, Padic.norm_p_pow,
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 k.factorial_ne_zero), Padic.valuation_natCast]
  exact div_le_one_of_le₀ (zpow_le_zpow_right₀ h (by simpa using padicValNat_factorial_le p k)) (by positivity)
end ProPGrothendieck.SurfaceGroupOuterActions.K

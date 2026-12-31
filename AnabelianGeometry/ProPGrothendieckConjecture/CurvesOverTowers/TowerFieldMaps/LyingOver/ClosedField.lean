import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.HyperbolicCurve
import AnabelianGeometry.ProPGrothendieckConjecture.Birational.PadicCurves.ClosedConstants
import AnabelianGeometry.ProPGrothendieckConjecture.Birational.PadicCurves.FixedFields
import AnabelianGeometry.ProPGrothendieckConjecture.Birational.AlgebraicCurves.EmbeddingOpenMap
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.TripodPlaces
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SemilinearExtension
import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.PadicLogarithm
import AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.NumberFieldStatements
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.NoInertia
import AnabelianGeometry.ProPGrothendieckConjecture.Birational.GeometricIsomorphism.LargerConstants
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Tower
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CurveGroupAndCusps
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.InertiaGroups.Decomposition.SmallElements

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.Birational₂ ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves IntermediateField Filter Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p n : ℕ} [hp : Fact p.Prime]
structure tbM (n : ℕ) (X : HyperbolicCurve) {Z : ClosedCurveField p} (A : CurveWithCusps Z) (ω : X.Ω ≃+* Z.Ω) (ι : X.G →* Z.Au) : Prop where
  i : ∀ g x, ι g (ω x) = ω (g x)
  c : ∀ x, ω x ∈ Z.ConstantField₃ ↔ IsAlgebraic X.L x
  hy : A.IsHyperbolic₂
  j : A.J = (Ge X.F).map ι
  k : A.K = X.T.fixingSubgroup.map ι
  nm : ∀ g, A.NormalisesGroupAndCusps (ι g)
  sn : Birational₂.IsSubnormalUpToFiniteIndex n (Z.res.comp ι).range
  nr : HyperbolicCurves.HoldsNearIdentity₃ Z fun s => Z.res s ∈ (Z.res.comp ι).range → s ∈ ι.range
  af : X.IsAffineCurve → A.C.Nonempty
variable {X Y : HyperbolicCurve} {Z Z' : ClosedCurveField p} {A : CurveWithCusps Z} {A' : CurveWithCusps Z'} {ω ω' ι ι'} (M : tbM n X A ω ι) (M' : tbM n Y A' ω' ι') {r : X.G →* X.P} {r' : Y.G →* Y.P}
include M
include M'
end ProPGrothendieck.CurvesOverTowers

import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.FormalCocycles
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.Proportionality
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.FormInjectivity
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.Lemmas.Part01

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise Matrix
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
variable {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q}
theorem eventually_places_of_eventually_cofinite {R : X.ValuationRings → Prop} (h : ∀ᶠ z in cofinite, ∀ V ∈ X.PP A.t {z}, R V) : ∀ᶠ V in A.𝓩, R V.1 :=
  eventually_comap.2 (h.mono fun _ k V e => k V ⟨V.2.1, V.2.2.1, e⟩)
end ProPGrothendieck.HyperbolicCurves

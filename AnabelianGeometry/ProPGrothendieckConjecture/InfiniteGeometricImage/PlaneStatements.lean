import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleCaseStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LeafStatements
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.PolynomialLayers

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (K : Subgroup (MulAut Q)) (θ d : MulAut Q →₀ ℂ_[p]) (α β : ℂ_[p]) {U : Subgroup Q} (x : Q → ℂ_[p]) (a : Q → Polynomial ℂ_[p])
variable (t : U →* ℂ_[p]) (E : U → PolynomialPowerSeries ℂ_[p]⟦X⟧)
def PlaneCharacter (y : U) : PolynomialPowerSeries ℂ_[p]⟦X⟧ := mk fun j => (t y / j.factorial) • (.C (rescale (x y) (exp _)) * (a y ^ j).map C)
def PlaneCocycles : Submodule (PolynomialPowerSeries ℂ_[p]⟦X⟧) (U → PolynomialPowerSeries ℂ_[p]⟦X⟧) := .span _ {c | (∀ i n j, Continuous (cf i n j ∘ c)) ∧ ∀ y z, c (y * z) = c y + E y * c z}
end
end ProPGrothendieck.SO.P

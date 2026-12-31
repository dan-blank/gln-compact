import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.PowerSeries.TopologicalNilpotence
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.PolynomialFunctionOperators

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Finset ProPGrothendieck.SO.P Filter Topology Matrix
open scoped Classical PowerSeries.WithPiTopology
attribute [local instance 2000] tR
section
variable {k : Type} [Field k]
def IsVariableShift (s : k) (σ : PolynomialPowerSeries k⟦X⟧ →+* PolynomialPowerSeries k⟦X⟧) : Prop := ∀ j f, X ^ j ∣ σ f - ∑ m ∈ range j, (s ^ m / m.factorial) • (aw ^ m) f
variable {Y : Type} {s : k} {σ} (h : IsVariableShift s σ)
include h
end
variable {p : ℕ} [hp : Fact p.Prime] {Y : Type} (t : Y → Y)
variable {t}
end ProPGrothendieck.SO.A.U

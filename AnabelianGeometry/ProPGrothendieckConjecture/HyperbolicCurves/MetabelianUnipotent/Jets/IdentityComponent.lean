import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Jets.NearbyPlaces

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion Topology
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {h n : ℕ} {x : Ix h → Y.Q} {l : Y.Q → ℂ_[p]} {z : ℂ_[p]} {ψ : CharacterSpace₂ p (⊤ : Subgroup Y.Q)}
variable (l n z ψ) in
def isIdentityComponentPoint : Prop := ‖z‖ ≤ p ^ n ∧ ∀ u, ‖l u‖ * p ^ (n + 2) ≤ 1 → ψ.1 u = exp (z * l u)
variable (l) in
abbrev identityComponentPoints₂ : Type := {q : ℂ_[p] × CharacterSpace₂ p (⊤ : Subgroup Y.Q) // ∃ n, isIdentityComponentPoint n l q.1 q.2}
variable (hl : IsBoundedHom ⊤ l) {F : identityComponentPoints₂ l → ℂ_[p]}
include hl
variable (S : NodalCurveWithGroup p Y.Q Y.g) (fr : Y.IsSurfaceSystemOf ⊤ x) (i : Ix h)
include S fr i
end ProPGrothendieck.HyperbolicCurves

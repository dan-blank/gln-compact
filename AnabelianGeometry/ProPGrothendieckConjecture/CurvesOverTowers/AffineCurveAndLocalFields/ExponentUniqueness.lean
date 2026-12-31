import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.KummerExponents

namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace PadicInt IntermediateField
variable {p : ℕ} [Fact p.Prime] {ζ : ℕ → Qb p} {σ : padicAbsGaloisGroup p} {x : ℂ_[p]}
theorem norm_coe_Qb (v : Qb p) : ‖(v : ℂ_[p])‖ = ‖v‖ := norm_algebraMap' ℂ_[p] v
end ProPGrothendieck.CurvesOverTowers

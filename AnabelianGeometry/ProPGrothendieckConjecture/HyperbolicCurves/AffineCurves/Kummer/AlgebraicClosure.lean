import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.NonconstantUnit
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodMaps.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedLine AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t y : X.Ω}
theorem subPadic_self : IsSubPadic p ℚ_[p] := ⟨ℚ_[p], _, inferInstance, ⟨∅, Subsingleton.elim _ _⟩, ⟨.id _⟩⟩
end ProPGrothendieck.HyperbolicCurves

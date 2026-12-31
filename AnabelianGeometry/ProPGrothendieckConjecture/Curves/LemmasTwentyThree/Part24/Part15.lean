import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part05
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Main
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part15
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part18
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part21
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.ValuationRings
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part11
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part12
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part08
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.W.X
open IntermediateField ProPGrothendieck.CurveTowers.S Filter Topology PowerSeries
open ProPGrothendieck.CurveTowers.A.H (HasOrderAt₂ PlacesInDistinctOrbits PlaceCondition HasDivisor₂ IsLevelMapOver)
open scoped Pointwise
variable {p : ℕ} {Y : CharPTower p} {W A : ValuationSubring Y.E} {s : Y.E} {u u' : Y.E⟦X⟧} {f f' : Y.k⟦X⟧}
variable (A u f) in
def CuspidalAuxiliaryCondition : Prop := ∀ n, Y.HasValueAtPlace₈ A (coeff n u) (coeff n f)
theorem ev_const₂ (c) : Y.HasValueAtPlace₈ A (algebraMap _ _ c) c := by simp [CharPTower.HasValueAtPlace₈]
theorem CuspidalAuxiliaryCondition.k (f) : CuspidalAuxiliaryCondition A (PowerSeries.map (algebraMap _ _) f) f := fun n => ev_const₂ _
end ProPGrothendieck.CurveTowers.W.X

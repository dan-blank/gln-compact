import AnabelianGeometry.Foundations.FundamentalGroups.CyclicCoverFiniteness.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.Statements
import AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.FunctionalEquation
import AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.MultiplicationTable
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.AlmostAllPlacesStatement
import AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.Statements
import AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs

namespace PadicSections.G.ShafarevichCurves
open _root_.PadicSections.B _root_.PadicSections.V PadicSections.G.UltralimitFunctionField IsLocalRing

def IsReductionOfMulTable {E L Fb : Type} [Field E] [Field L] [Algebra E L] {T : Finset L} (D : DegreeOnePlaceMulTable E L T) {u : ValuationSubring E} [Field Fb]
    [Algebra (IsLocalRing.ResidueField u) Fb] (G : GoodRed E u L Fb) : Prop :=
  UnitsClosureSubring D.Z ≤ u.toSubring ∧ G.NoDefectBy D.x ∧ (∀ i, D.om i ∈ G.A) ∧ (∀ f ∈ T, G.A.valuation f = 1) ∧
  LinearIndependent (IsLocalRing.ResidueField u) (fun a : ℕ × Fin (D.m + 1) => G.red D.x ^ a.1 * G.red (D.om a.2)) ∧
  IntermediateField.adjoin (IsLocalRing.ResidueField u) (insert (G.red D.x) (Set.range fun i => G.red (D.om i))) = ⊤
end PadicSections.G.ShafarevichCurves

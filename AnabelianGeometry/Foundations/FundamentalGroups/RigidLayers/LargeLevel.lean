import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import AnabelianGeometry.Foundations.RepresentationTheory.ElementarySubgroups.Main
import AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Descent
import AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Lattice
import AnabelianGeometry.Foundations.RepresentationTheory.InducedCharacters.Main
import AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.MatrixRepresentation
import AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.TowerArbitraryGenus
import AnabelianGeometry.Foundations.Curves.PicardTorsion.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.FrattiniOpenness.KummerInduction
import AnabelianGeometry.Foundations.FundamentalGroups.KummerGeneration.Main
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.AbstractSeries
import AnabelianGeometry.Foundations.FundamentalGroups.FrattiniOpenness.OpenOfFiniteFixedField
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.ValuationSubringExtension

noncomputable section

namespace PadicSections
namespace G
namespace MarkedCurveModel

open B UltralimitFunctionField

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem isOpen_frattini_towerGaloisGroup {p : ℕ} (hk : IsAlgClosed k) (hA : IsAlgClosed A) (halg : Algebra.IsAlgebraic L A)
    (hL : B.IsFunField k L) (hp : p.Prime) (hc : CharP k p) (hl : l.Prime) (hlp : l ≠ p)
    (hPic : UltralimitFunctionField.PicAll) (hS : S.Finite) (m : ℕ) :
    IsOpen (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l m : Set (towerGaloisGroup₂ k L A l S)) :=
  FrattiniOpenByKummer.frattiniSeriesIsOpen_of_towerKummerTheory TowerGaloisKummerLayer.towerGaloisKummerGenerated_holds hPic towerKummerTheory_holds k L A p l hk hc hp hl hlp hL hA halg S hS m

end MarkedCurveModel
end G
end PadicSections

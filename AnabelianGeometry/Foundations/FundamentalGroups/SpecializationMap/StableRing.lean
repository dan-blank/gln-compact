import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import AnabelianGeometry.Foundations.RepresentationTheory.ElementarySubgroups.Main
import AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Descent
import AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Lattice
import AnabelianGeometry.Foundations.RepresentationTheory.InducedCharacters.Main
import AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.MatrixRepresentation
import AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.TowerArbitraryGenus
import AnabelianGeometry.Foundations.Curves.PicardTorsion.Statement

noncomputable section

namespace PadicSections
namespace G

open B

def twistedField (Ω : Type) : Type := Ω

instance twistedField.instField (Ω : Type) [Field Ω] : Field (twistedField Ω) := inferInstanceAs (Field Ω)

instance twistedField.instAlgClosed (Ω : Type) [Field Ω] [IsAlgClosed Ω] : IsAlgClosed (twistedField Ω) :=
  inferInstanceAs (IsAlgClosed Ω)

end G
end PadicSections

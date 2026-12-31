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

def GrdKeeps {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (HPlace k₁ L)} (O : ValuationSubring k₁) (φ : twT k₁ L A l S ≃+* twT k₁ L A l S) : Prop :=
  (∀ x : L, ∃ y : L, φ (algebraMap L _ x) = algebraMap L _ y) ∧
    ∀ c : k₁, ∃ c' : k₁, φ (algebraMap L _ (algebraMap k₁ L c)) = algebraMap L _ (algebraMap k₁ L c') ∧
      (c ∈ O ↔ c' ∈ O)

end G
end PadicSections

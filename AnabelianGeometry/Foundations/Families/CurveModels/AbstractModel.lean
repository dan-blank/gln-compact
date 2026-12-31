import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import AnabelianGeometry.Foundations.RepresentationTheory.ElementarySubgroups.Main
import AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Descent
import AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Lattice
import AnabelianGeometry.Foundations.RepresentationTheory.InducedCharacters.Main
import AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.MatrixRepresentation
import AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyCalculus
import AnabelianGeometry.Foundations.Families.UltraproductLimits.Isomorphism
import AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.Statement
import AnabelianGeometry.Foundations.LFunctions.OrbitEulerProducts.Statement
import AnabelianGeometry.Foundations.Families.DefinableFunctions.ClosureProperties

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

structure FilteredFunctionFieldFamily where
  O : Type
  AF : Filter O
  k : Type
  [fk : Field k]
  L : O → Type
  [fL : ∀ o, Field (L o)]
  [aL : ∀ o, Algebra k (L o)]
  c : ∀ o, HPlace k (L o)
  DX : Subring (O → k)
  AA : Subring ((o : O) → L o)
  F : Type
  [fF : Field F]
  cl : DX →+* F
  N : Type
  [fN : Field N]
  k1 : Subfield N
  io : F →+* N
  Si : Type
  [gS : Group Si]
  [act : MulSemiringAction Si N]
  c1 : HPlace k1 N
  cL : AA →+* N

attribute [instance] FilteredFunctionFieldFamily.fk FilteredFunctionFieldFamily.fL FilteredFunctionFieldFamily.aL FilteredFunctionFieldFamily.fF FilteredFunctionFieldFamily.fN FilteredFunctionFieldFamily.gS FilteredFunctionFieldFamily.act

end HR
end G
end PadicSections

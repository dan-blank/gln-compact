import AnabelianGeometry.Foundations.Curves.FunctionFields.SinglePoleFunction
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
import AnabelianGeometry.Foundations.Curves.SeriesEvaluation.ValuesAtPlace
import AnabelianGeometry.Foundations.Curves.PointsOverFiniteFields.FinitePoles
import AnabelianGeometry.Foundations.Curves.DivisorNormalForm.BasePoints
import AnabelianGeometry.Foundations.Curves.MovingDivisors.LargeReducedDivisor
import AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section

namespace PadicSections
namespace G
namespace ModCC1A

open B

set_option linter.unusedSectionVars false

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem valAt_iff {V : HPlace k F} {f : F} (hf : f ∈ V.1) {a : k} : HR.ValAt V f a ↔ HValAt V f a :=
  ⟨fun h => h.1 hf, fun h => ⟨fun _ => h, fun h' => absurd hf h'⟩⟩

theorem valAt_exists (hF : IsFunField k F) (V : HPlace k F) (f : F) : ∃ a, HR.ValAt V f a := by
  by_cases hf : f ∈ V.1
  · exact ⟨UniformizerSeriesValues.ev V f, (valAt_iff hf).2
      (UniformizerSeriesValues.ev_spec (place_deg_eq_one_of_isAlgClosed₂ hF V) ((V.1.valuation_le_one_iff f).2 hf))⟩
  · exact ⟨0, fun h => absurd h hf, fun _ => rfl⟩

end ModCC1A
end G
end PadicSections

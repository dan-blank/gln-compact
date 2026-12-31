import Functoriality.TensorProducts.Statements.IntermediateStatements
import Functoriality.Statements.PadicGroups.ParabolicInduction.CyclicSection
import Functoriality.SmallRank.LFunctions.EntireConverseTheorem.Main
section
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.Cp
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp
open CyclicBaseChange.C (IAb NiceX ArchEntireContinuation)
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (jG)
open RankinSelbergTheory (em iT ad χb PartialWhittakerCoefficient pW IsRationalFundamentalDomain Au IsSmoothBoundedCuspidal Fix Adm Fac)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (supp)
variable {k : Fld} [NumberField k] {n : ℕ}
def _root_.FontaineMazurTheory.ConverseTheoremStandardData.f (D : ConverseTheoremStandardData k n) : AutomorphicTensorProduct.Pl k → ℤ := D.nice.choose_spec.choose
abbrev _root_.FontaineMazurTheory.ConverseTheoremStandardData.L (D : ConverseTheoremStandardData k n) := ∀ u : AutomorphicTensorProduct.Pl k, RamifiedLocalData (D.t u) (lch D.ω u) (D.f u)
end FontaineMazurTheory.Cp
end
end

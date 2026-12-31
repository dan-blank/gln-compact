import Functoriality.TensorProducts.Statements.IntermediateStatements
import Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.ConeSections
import Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.StripBounds
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.J
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open UnitaryWhittaker.SectionKernelFamily (LL Fa Fl)
open CyclicBaseChange.C (BlockParityCondition blockRealParameter prC)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
section defs
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
def Law {ι : Type} [Fintype ι] (M : ArchimedeanGL₃ K m → ι → ι → ℂ) (h : ι → ArchimedeanGL₃ K m → ℂ) : Prop :=
  ∀ κ ∈ ArchimedeanMaximalCompactGL K m, ∀ i g, h i (g * κ) = ∑ j, M κ i j * h j g
end defs
end FontaineMazurTheory.J

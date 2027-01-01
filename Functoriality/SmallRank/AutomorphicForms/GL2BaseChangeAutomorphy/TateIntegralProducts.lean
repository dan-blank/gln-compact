import Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.VoronoiTateStatement
import Functoriality.SmallRank.LFunctions.RankinSelbergGL2.Statements
import Functoriality.SmallRank.Adeles.ThetaSums.MirabolicUnfolding
import Functoriality.SmallRank.LFunctions.EulerProducts.ProductHaarMeasure
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Functoriality.SmallRank.Adeles.ThetaSums.FiniteFourierTransform
import Functoriality.SmallRank.LFunctions.EulerProducts.ProductHaarMeasure
import Functoriality.SmallRank.Adeles.ThetaSums.FiniteFourierTransform
import Functoriality.SmallRank.LFunctions.TateThesis.TwoVariableEquation
import Functoriality.SmallRank.Statements.BaseChangeAndInduction.Part04
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical NNReal ENNReal
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.TateProductIntegrals
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK finiteAdeleAddChar trI psi)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin pureTensor₃ ArchimedeanFourierTransform₂ Ff μR μF μI μf)
open RankinSelbergTheory.EisensteinWhittakerGL2 (ArchimedeanIdele)
open WeilDeligneTheory (ptV Pt)
open WeilDeligneTheory.F (od)
instance emp {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] : IsEmpty (RP K) :=
  ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
end CyclicBaseChange.E.TateProductIntegrals
end
end

import Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.Statement
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.OrbitalIntegrals
import Functoriality.SmallRank.Adeles.ThetaSums.SchwartzBruhatPoisson
import Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.OrbitInvolution
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK)
open RankinSelbergTheory (G AdelicRowVector wt ad μV)
open RegularOrbitalIntegrals (mu_mul mu_ne mu_norm matrixPart_mk rw_mk cl_mk)
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
instance yT1 : TopologicalSpace ((AdelicRowVector K (Fin k) × AdelicRowVector K (Fin k)) × G K k) := instTopologicalSpaceProd
end CyclicBaseChange.E.OrbitInvolution
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
namespace OrbitInvolution
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK)
open RankinSelbergTheory (G AdelicRowVector wt ad μV)
open RegularOrbitalIntegrals (mu_mul mu_ne mu_norm matrixPart_mk rw_mk cl_mk toA_act act_cont act_act mu_cont)
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
instance yT2 : TopologicalSpace (G K k × G K k) := instTopologicalSpaceProd
end OrbitInvolution
end CyclicBaseChange.E

end
end

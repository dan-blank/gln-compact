import Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.Statement
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.Adeles.ThetaSums.FiniteFourierTransform
import Functoriality.SmallRank.LFunctions.RankinSelberg.Calculus
import Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
namespace GeneralProductFunction
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)

variable {K : Type} [Field K] [NumberField K] {k : ℕ}
section loc
variable {v : Pl K}
abbrev I2 (k : ℕ) : Type := Fin k ⊕ Fin k
def ν2 (v : Pl K) (k : ℕ) : Measure (I2 k → Fv K v) := Measure.pi fun _ => SymplecticTransfer.localFieldHaar v
end loc
section glob
open RankinSelbergTheory (pureTensor₃ ArchimedeanFourierTransform₂ FT)
open RankinSelbergTheory.D (IsLocalBruhatFamily pf)
variable {v : Pl K}
instance : (ν2 v k).IsAddHaarMeasure := by unfold ν2; infer_instance
end glob
end GeneralProductFunction
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
namespace HaarProductFactorisation
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {v : Pl K}
instance t2G : T2Space (GLv (Fin k) v) := (SimpleTraceFormula.Soft.locallyCompactGroup_localGL (K := K) (n := k) v).toT2Space
end HaarProductFactorisation
end CyclicBaseChange.E
end
end

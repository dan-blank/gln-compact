import Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.Statement
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.Adeles.ThetaSums.PureTensors
import Functoriality.SmallRank.LFunctions.ConverseTheorem.Convergence
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.BlockAlgebra
import Functoriality.SmallRank.LFunctions.ConverseTheorem.IwasawaForm
import Functoriality.SmallRank.LFunctions.ConverseTheorem.ArchimedeanIntegral
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.FiniteDifferenceOscillation
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp Kf mem_Kf)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG tG jG_tG_eq_self isClosedEmbedding_jG AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK finiteAdeleAddChar trI psK)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain inf ad iT Lev wt em Bd PartialWhittakerCoefficient rv)
open UnitaryConverseTheorem (hI nI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (AdelicColumnRadical ColumnRadicalFundamentalDomain νV qV sA mem_adelicColumnRadical)
open SymplecticTransfer (UniT supA)
variable {K : Type} [Field K] [NumberField K]
variable {j : ℕ}
abbrev AdelicMatrix₂ (K : Type) [Field K] [NumberField K] (j : ℕ) := Matrix (Fin j) (Fin j) (AdeleRingProduct K)
def EF (D : ℕ) (Y : AdelicMatrix₂ K j) : Prop := ∀ a b, (D : FiniteAdeles₄ K) * (Y a b).2 ∈ IntegralFiniteAdeles₃ K
theorem EF.mul {D D'} {Y Y' : AdelicMatrix₂ K j} (a : EF D Y) (b : EF D' Y') : EF (D * D') (Y * Y') := fun r s => by
  have e : ((Y * Y') r s).2 = ∑ l, (Y r l).2 * (Y' l s).2 := map_sum (RingHom.snd _ _) _ _
  rw [e, Finset.mul_sum]
  refine sum_mem fun l _ => ?_
  convert mul_mem (a r l) (b l s) using 1
  push_cast; ring
theorem EF.lev {L} {Y : AdelicMatrix₂ K j} (h : EF L Y) : Lev L (mk Y 0 0) := fun i => by
  rcases i with ⟨r, s⟩ | r | r
  · exact h r s
  all_goals simp [mk, zero_mem]
abbrev Fa (K : Type) [Field K] [NumberField K] (j : ℕ) := GL (Fin j) K → AdelicMatrix₂ K j → ℂ
end CyclicBaseChange.E.FiniteDifferenceOscillation
end
end

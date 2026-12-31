import Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
import Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Functoriality.Statements.AutomorphicForms.AdmissibleFields.ConjugateFields
import Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import Functoriality.Statements.Statements.AutomorphicRepresentations.TemperednessRigidity
import Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Functoriality.Statements.AutomorphicForms.ConstantTerm.Basic
import Functoriality.Statements.AutomorphicForms.ConstantTerm.BlockUnipotent
import Functoriality.Statements.AutomorphicForms.ConstantTerm.LeviCentreFinite
import Functoriality.Statements.AutomorphicForms.ConstantTerm.Descent
import Functoriality.Statements.AutomorphicForms.ConstantTerm.FrobeniusReciprocity
import Functoriality.Statements.AutomorphicForms.ConstantTerm.MonicPolynomialFactors
import Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters
import Functoriality.TensorProducts.Statements.TensorProducts
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ GF)
open UnitaryConverseTheorem (LocalFunctionSpaces Pif LocFam HasLocallyUniformModerateGrowth GLFiniteAdeles)
open LocalHarmonicAnalysis.LinkedSegments (cl supp)
open BaseChangeAndInduction (CD ccM lch UH MeromorphicEq)
open AutomorphicTensorProduct (ψv)
open TotallyRealFunctoriality (WhittakerFamily TpA)
open ArchimedeanWhittakerTheory.R (IsDiscreteSeriesBlockData bp cn cZ Str)
open CyclicBaseChange.C (BlockParityCondition blockRealParameter prC invArchLFactorOfParameters ArchEntireContinuation IAb NiceX CriticalStripHolomorphy)
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsRep IsSubquotientLocalComponent SubquotientReceivesModule HasSubquotientSatakeParameter StdAt AtI famC InIndI)
open ArchimedeanWeilGroup (IsStandardRealParameter IsStandardComplexParameter RealParameter₃ ComplexParameter₄)
section arch
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
def archimedeanPureTensor (f : RP K → GL (Fin m) ℝ → ℂ) (f' : CP K → GL (Fin m) ℂ → ℂ) (g : ArchimedeanGL₃ K m) : ℂ := (∏ w, f w (g.1 w)) * ∏ w, f' w (g.2 w)
def Ord (k : RP K → Fin m → ℕ) (c : ArchimedeanWhittakerTheory.Par K m) : Prop :=
  (∀ w, Antitone fun i => ((cn k c).1 w i).re) ∧ ∀ w, Antitone fun i => (c.2 w i).re
def HasSmallRealParts (b : ℝ) (k : RP K → Fin m → ℕ) (c : ArchimedeanWhittakerTheory.Par K m) : Prop := ∀ i, (∀ w, |((cn k c).1 w i).re| < b) ∧ ∀ w, |(c.2 w i).re| < b
end arch
def TowerPoleOrdersAllFields : Prop := ∀ (k : Fld) [NumberField k], CriticalStripHolomorphy k
end FontaineMazurTheory

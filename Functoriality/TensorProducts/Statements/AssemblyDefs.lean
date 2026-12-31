import Functoriality.TensorProducts.Statements.IntermediateStatements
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
open CyclicBaseChange.C (CriticalStripHolomorphy)
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsRep IsSubquotientLocalComponent SubquotientReceivesModule HasSubquotientSatakeParameter StdAt AtI famC InIndI HasDeterminantExponent MatchI ExtendsToCompletion FamPar tw)
open ArchimedeanWeilGroup (IsStandardRealParameter IsStandardComplexParameter RealParameter₃ ComplexParameter₄)
section defs
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L] {n : ℕ}
def pu (σ : K ≃+* L) (U : Submodule ℂ (Fa K n)) : Submodule ℂ (Fa L n) := U.map (LinearMap.funLeft ℂ ℂ (cjG σ.symm))
end defs
end FontaineMazurTheory

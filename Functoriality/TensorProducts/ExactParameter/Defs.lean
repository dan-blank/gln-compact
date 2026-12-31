import Functoriality.TensorProducts.Statements.IntermediateStatements
import Functoriality.TensorProducts.SphericalComponent.CompactAverage
import Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Functoriality.Statements.AutomorphicForms.InducedModules.OrthogonalProjection
import Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.Places
import Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Functoriality.Statements.AutomorphicForms.Parameters.TemperedInfinitePlace
import Functoriality.Statements.AutomorphicForms.ConstantTerm.Admissibility
import Functoriality.Statements.AutomorphicRepresentations.GaloisParameterUniqueness
import Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open SymplecticTransfer (rt)
open SymplecticTransfer.LB (fx)
open LocalHarmonicAnalysis.Jac (Inv)
open RankinSelbergTheory (ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open UnitaryConverseTheorem (LocalFunctionSpaces Pif LocFam GLFiniteAdeles)
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsRep IsSubquotientLocalComponent SubquotientReceivesModule AtI Fin' Pre)
open AutomorphicRepComparison.ScalarSubquotient (Stab IsIrreducibleSubquotient Line)
open InducedModule (AdelicLeviFunction AdelicLevi slc finiteVectorTensor globalInducedModule finitePlaceProjection GenBy IsFinitelyGeneratedGK)
open InducedModule.IsotypicModuleQuotient (SmV localRightTranslationRep)
open RamanujanSelberg (GK Pl cj capelli)
open CompactSubgroupAverage (av)
def IdempotentOperatorsFiniteSpan : Prop := ∀ (G X Y : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] (τ : Representation ℂ G X) (ρ : Representation ℂ G Y) (C L : Subgroup G)
  (hC : IsCompact (C : Set G)) (hL : IsCompact (L : Set G)) (I : Submodule ℂ X), SymplecticTransfer.Smooth ρ → FiniteDimensional ℂ (fx ρ C) →
  FiniteDimensional ℂ (fx ρ L) → I ≤ Submodule.span ℂ {x | ∃ j : Y →ₗ[ℂ] X, (∀ g y, j (ρ g y) = τ g (j y)) ∧ ∃ y, x = j y} →
  ∃ s : Finset G, ∀ g, ∃ c : G → ℂ, ∀ φ ∈ I, (∀ l ∈ L, τ l φ = φ) → av τ hC (τ g φ) = ∑ x ∈ s, c x • av τ hC (τ x φ)
end FontaineMazurTheory

import Functoriality.SmallRank.Adeles.ThetaSums.SchwartzBruhatPoisson
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.Statement
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GeometricSideTranspose
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG jG_tG_eq_self adelicEmbedding_rational_eq_map isClosedEmbedding_jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK sA ColumnRadicalFundamentalDomain νV AdelicColumnRadical jH jH_mk1_eq_self isClosedEmbedding_jH adelicGL_embedding_injective mk1 mem_adelicColumnRadical rG jH_rG_eq_map mem_ΓL qV)
open RankinSelbergTheory (G AdelicRowVector IsRationalFundamentalDomain μV ad iT em AdelicVectorFundamentalDomain rv)
open SymplecticTransfer (UniT supA)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
instance : (νV j K 1).IsHaarMeasure := (qV 1).1
attribute [local instance] RankinSelbergTheory.ra
end CyclicBaseChange.E.GeometricSideTranspose
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace CyclicBaseChange.E.GeometricSideTranspose
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG jG_tG_eq_self adelicEmbedding_rational_eq_map isClosedEmbedding_jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK sA ColumnRadicalFundamentalDomain νV AdelicColumnRadical jH jH_mk1_eq_self isClosedEmbedding_jH adelicGL_embedding_injective mk1 mem_adelicColumnRadical rG jH_rG_eq_map mem_ΓL qV)
open RankinSelbergTheory (G AdelicRowVector IsRationalFundamentalDomain μV ad iT em AdelicVectorFundamentalDomain rv wt)
open SymplecticTransfer (UniT supA)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
instance mmG (n : ℕ) : MeasurableMul (G K n) := ContinuousMul.measurableMul
instance cΓ (n k : ℕ) : Countable (RankinSelbergTheory.ΓR K n k) :=
  Set.Countable.to_subtype (s := (RankinSelbergTheory.ΓR K n k : Set (G K n))) ((Set.countable_range (rationalToAdelicGL₄ K (Fin n))).mono (by
    rintro _ ⟨γ, _, e⟩; exact ⟨γ, e⟩))
end CyclicBaseChange.E.GeometricSideTranspose
end
end

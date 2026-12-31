import Functoriality.SmallRank.LFunctions.UnitaryUnfolding.SiegelSetsEmbedding
import Functoriality.SmallRank.AutomorphicForms.UnitaryWhittaker.FlathHypotheses
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace Cv
open SymplecticTransfer UnitaryLift EisensteinContinuation.K
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV eR AdelicMaximalCompact₂ jG tG matL pF)
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem mat_emb (x : AdelicUnitaryNN E n) : UnitaryLift.mat (emb x) = fromBlocks (UnitaryLift.mat x) 0 0 1 := rfl
end Cv
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace Cv
open SymplecticTransfer UnitaryLift EisensteinContinuation.K
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV eR AdelicMaximalCompact₂ jG tG matL pF)
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem emb_mem_unipotent {x : AdelicUnitaryNN E n} (hx : x ∈ EvenUnitaryBorelRadical n (AdeleRingProduct E)) : emb x ∈ OddUnitaryBorelRadical n (AdeleRingProduct E) := by
  rw [EvenUnitaryBorelRadical, mem_unipotentRadical_iff] at hx
  rw [OddUnitaryBorelRadical, mem_unipotentRadical_iff, mat_emb]
  rintro (a | a) (b | b) hab
  · simp only [fromBlocks_apply₁₁, one_apply, Sum.inl.injEq]
    rw [hx a b (by simpa [wG] using hab), one_apply]
  · rcases a with a | a
    · have := a.2; simp [wG, wtB] at hab; omega
    · simp [fromBlocks]
  · simp [fromBlocks]
  · simp [fromBlocks]
end Cv
end UnitaryWhittaker
end
end

import Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.Defs
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RapidDecay
import Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RadialAverage
import Functoriality.SmallRank.RealGroups.JacquetIntegrals.WeightedSeminorms
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Set
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace GT.UniformModerateGrowthExponent
open AutomorphicRepresentationsGL hiding IsCusp
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI Cu Fix)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG aT pF)
variable {K : Type} [Field K] [NumberField K]
theorem rad_eq (b : Fin 2) : LocalHarmonicAnalysis.StrongMultiplicityOne₂.adelicUnipotentRadicalGL₂ 2 K (LocalHarmonicAnalysis.CuspFormDecay.wc b) = (adelicUnipotentRadical K (Fin 2) fun a => if a ≤ b then 1 else 0).subgroupOf _ :=
  Subgroup.ext fun u => by
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicUnipotentRadicalGL, Subgroup.mem_subgroupOf, AutomorphicRepresentationsGL.mem_adelicUnipotentRadical]
  refine ⟨fun h => ⟨fun w => h.map (LocalHarmonicAnalysis.FlathNumberField.eR w), fun w => h.map (LocalHarmonicAnalysis.FlathNumberField.eC w), h.map (RingHom.snd _ _)⟩, fun h a b hab => ?_⟩
  refine LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => (h.1 w a b hab).trans ?_) (fun w => (h.2.1 w a b hab).trans ?_)
    ((h.2.2 a b hab).trans ?_) <;> simp only [Matrix.one_apply] <;> split_ifs <;> rfl
theorem rad_mem (b : Fin 2) (hb : ∃ c, b < c) : LocalHarmonicAnalysis.StrongMultiplicityOne₂.adelicUnipotentRadicalGL₂ 2 K (LocalHarmonicAnalysis.CuspFormDecay.wc b) ∈ 𝒩 K (Fin 2) := ⟨b, hb, rad_eq b⟩
end GT.UniformModerateGrowthExponent
end
end

import Functoriality.TensorProducts.JacquetIntegral.LimitsAlongLine
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.J.C
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R UnitaryWhittaker.SectionKernelFamily
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
variable {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {k : RP K → Fin m → ℕ} {c : Par K m} {f f' : ArchimedeanGL₃ K m → ℂ}
  {lN : Measure (ArchUnipotent K m)} [lN.IsHaarMeasure] {ν : Measure (ArchimedeanGL₃ K m)} [ν.IsHaarMeasure] {Θ J₀ Je : Par K m → ℂ} {c₁ : Par K m}
  {L : ℂ → Par K m} {r : ℕ}
local notation "FT" => UnitaryWhittaker.ArchimedeanZetaAssembly.FT
end FontaineMazurTheory.J.C

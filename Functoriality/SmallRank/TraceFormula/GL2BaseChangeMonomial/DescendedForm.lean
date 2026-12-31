import Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.SmoothVectors
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.DescentPointStabiliser
import Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Defs
import Functoriality.SmallRank.LFunctions.LocalRankinSelberg.EpsilonMonomial
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.Statement
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.FreeActionOrbitIntegrals
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.DescendedLocalForm
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open FreeActionSection RegularOrbitalIntegrals
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
open SmoothVectorCosetAverage (iTv_mul iTv_inv iTv_one cont_iTv e_uni)
variable {K : Type} [Field K] [NumberField K] {j n : ℕ} {v : Pl K}
abbrev G2 (v : Pl K) (n : ℕ) := GLv (Fin n) v × GLv (Fin n) v
variable {b : Bool} {Δ : (G2 v (j + 1) → ℂ) →ₗ[ℂ] ℂ}
end CyclicBaseChange.E.DescendedLocalForm
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.DescendedLocalForm
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open FreeActionSection RegularOrbitalIntegrals
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
open SmoothVectorCosetAverage (iTv_mul iTv_inv iTv_one cont_iTv e_uni pairTranslation bp DeterminantShellIntegrand)
variable {K : Type} [Field K] [NumberField K] {j n : ℕ} {v : Pl K}
variable {b : Bool} {Δ : (G2 v (j + 1) → ℂ) →ₗ[ℂ] ℂ}
variable {B : Set ((Fv K v)ˣ × (Fv K v)ˣ)} {h : X (Fv K v) (j + 1) → ℂ} {H : X (Fv K v) j → ℂ} {ρ : (Fv K v)ˣ}
end DescendedLocalForm
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
end CyclicBaseChange.E
end
end

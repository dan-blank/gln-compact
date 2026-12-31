import Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
import Functoriality.SmallRank.LFunctions.LocalRankinSelberg.MirabolicEmbeddings
import Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.Statement
import Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open LocalHarmonicAnalysis.MirabolicRankinSelberg (LeadingInclusionMatrix emb upperLeftEmbedMatrix upperLeftEmbedMatrix_mul_leadingInclusion emb_val PtP mul_leadingInclusionMatrix_apply leadingInclusionMatrix_mul_apply)
variable {A : Type} [CommRing A] {j : ℕ}
abbrev E (h : GL (Fin j) A) : GL (Fin (j + 1)) A := emb j.le_succ h
def TT (A : Type) [CommRing A] (j : ℕ) : Subgroup (GL (Fin (j + 1)) A) where
  carrier := {t | t.val * LeadingInclusionMatrix A (j + 1) j = LeadingInclusionMatrix A (j + 1) j}
  one_mem' := by simp
  mul_mem' := fun {a b} (ha : _ = _) (hb : _ = _) => by
    simp only [Set.mem_setOf_eq]
    rw [Units.val_mul, Matrix.mul_assoc, hb, ha]
  inv_mem' := fun {a} (ha : _ = _) => by
    simp only [Set.mem_setOf_eq]
    conv_lhs => rw [← ha, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
def CutoffProductSet (Ω : Set (GL (Fin j) A)) (Q : Subgroup (GL (Fin (j + 1)) A)) : Set (GL (Fin (j + 1)) A) :=
  {x | ∃ ω ∈ Ω, ∃ t ∈ TT A j, ∃ k ∈ Q, x = E ω * t * k}
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
section
open Matrix Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open LocalHarmonicAnalysis.MirabolicRankinSelberg (LeadingInclusionMatrix PtP mul_leadingInclusionMatrix_apply leadingInclusionMatrix_mul_apply upperLeftEmbedMatrix)
open LocalHarmonicAnalysis.FlathNumberField (UG norm_entry_le_one_of_mem_UG isClosed_unitaryGroup_GL)
open AdelicSymplecticBasics (Pl Fv)
section rc
variable {𝕜 : Type} [RCLike 𝕜] {j : ℕ}
def UnitaryInvariantCompactNhd (𝕜 : Type) [RCLike 𝕜] (j : ℕ) : Set (GL (Fin j) 𝕜) :=
  {g | (∀ a b, ‖(g.val * g.valᴴ) a b‖ ≤ 2) ∧ ∀ a b, ‖((g⁻¹).valᴴ * (g⁻¹).val) a b‖ ≤ 2}
def ArchimedeanCutoffSet (𝕜 : Type) [RCLike 𝕜] (j : ℕ) : Set (GL (Fin (j + 1)) 𝕜) := CutoffProductSet (UnitaryInvariantCompactNhd 𝕜 j) (UG 𝕜 _)
end rc
section fin
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
def FinitePlaceCutoffSet (v : Pl K) (j : ℕ) : Set (GL (Fin (j + 1)) (Fv K v)) := CutoffProductSet (SymplecticTransfer.IntegralGLSubgroup v (Fin j) : Set _) (SymplecticTransfer.IntegralGLSubgroup v (Fin (j + 1)))
end fin
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open LocalHarmonicAnalysis.FlathNumberField (UG norm_entry_le_one_of_mem_UG isClosed_unitaryGroup_GL AdeleRingProduct ArchimedeanCompletionProduct jG adelicMatrixHom₂ tG eR eC eV iwasawa_adelicGL AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff iwasawa_exists_integralGL_mul_upperTriangular)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ ev GA)
open AutomorphicComparison (GLv)
open RankinSelbergTheory (G em)
open SimpleTraceFormula (cp)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
theorem sfinite_of_isHaarMeasure {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [SimpleTraceFormula.LG H] (m : Measure H) [m.IsHaarMeasure] :
    SFinite m := inferInstance
theorem sigmaFinite_of_isHaarMeasure {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [SimpleTraceFormula.LG H] (m : Measure H) [m.IsHaarMeasure] :
    SigmaFinite m := inferInstance
instance lgG (n : ℕ) : SimpleTraceFormula.LG (G K n) := { toBorelSpace := inferInstance }
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end

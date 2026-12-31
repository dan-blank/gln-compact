import Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.Statement
import Functoriality.SmallRank.MeasureTheory.QuotientMeasures.FundamentalDomains
import Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.MatrixLatticeSumBound
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi AdelicColumnRadical ColumnRadicalFundamentalDomain νV qV sA psK)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem jGi (z : G K j) : ((jG z)⁻¹).val = adelicMatrixHom₂ z⁻¹ := by rw [← _root_.map_inv]; rfl
variable {Φ : X (AdeleRingProduct K) j → ℂ} {M : ℝ} {L : ℕ} {k : ℝ}
instance gFC : FirstCountableTopology (G K j) := @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _ _ AutomorphicRepresentationsGL.secondCountable_adelic_group
instance vFC : FirstCountableTopology (AdelicColumnRadical j K 1) :=
  (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal : Topology.IsInducing fun n : AdelicColumnRadical j K 1 => n.1.1).firstCountableTopology
instance mCt : Countable (Matrix (Fin j) (Fin j) K) := inferInstanceAs (Countable (Fin j → Fin j → K))
instance countable_generalLinearGroup₂ : Countable (GL (Fin j) K) := Units.val_injective.countable
end CyclicBaseChange.E.MatrixLatticeSumBound
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2000
noncomputable section
namespace CyclicBaseChange.E.MatrixLatticeSumBound
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (AdelicColumnRadical)
open RankinSelbergTheory (G AdelicRowVector IsRationalFundamentalDomain ad lr iT rationalInverseTranspose)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
def dv (g : G K j) : AdeleRingProduct K := (adelicMatrixHom₂ g).det
theorem adelicDetValue_mul (g h : G K j) : dv (g * h) = dv g * dv h := by simp only [dv, _root_.map_mul, det_mul]
theorem adelicDetValue_one : dv (1 : G K j) = 1 := by simp only [dv, _root_.map_one, det_one]
theorem adelicDetValue_inv_mul (g : G K j) : dv g⁻¹ * dv g = 1 := by rw [← adelicDetValue_mul, inv_mul_cancel, adelicDetValue_one]
theorem dv_ratG_eq_det (a : GL (Fin j) K) : dv (rationalToAdelicGL₄ K _ a) = φK K a.val.det := by
  rw [dv, RankinSelbergTheory.adelicMatrix_rationalGL, RingHom.map_det]; rfl
theorem ite_unitCondition_eq_indicator_mul {S' : Finset (Pl K)} {γ : G K j} {t : K} (h : dv γ = φK K t) (ht : t ≠ 0) (x : ℂ) :
    (if UnS S' γ then x else 0) = thS S' t * x := by
  have e : ∀ v, ‖(cp v γ.2).val.det‖ = ‖algebraMap K (Fv K v) t‖ := fun v => by
    have : (cp v γ.2).val.det = LocalHarmonicAnalysis.FlathNumberField.eV v (dv γ) := by rw [dv, RingHom.map_det]; rfl
    rw [this, h]; rfl
  by_cases u : UnS S' γ
  · have : t ≠ 0 ∧ ∀ v ∉ S', ‖algebraMap K (Fv K v) t‖ = 1 := ⟨ht, fun v hv => (e v).symm.trans (u v hv)⟩
    rw [if_pos u, thS, if_pos this, one_mul]
  · have : ¬ (t ≠ 0 ∧ ∀ v ∉ S', ‖algebraMap K (Fv K v) t‖ = 1) := fun w => u fun v hv => (e v).trans (w.2 v hv)
    rw [if_neg u, thS, if_neg this, zero_mul]
end CyclicBaseChange.E.MatrixLatticeSumBound
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2000
noncomputable section
namespace CyclicBaseChange.E.MatrixLatticeSumBound
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK AdelicColumnRadical ColumnRadicalFundamentalDomain νV sA)
open RankinSelbergTheory (G AdelicRowVector IsRationalFundamentalDomain ad lr iT rationalInverseTranspose wt)
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
instance gSC : SecondCountableTopology (G K k) := AutomorphicRepresentationsGL.secondCountable_adelic_group
variable {C : UnitaryIdeleCharacterPair K} {μ : Measure (G K k)} {S' : Finset (Pl K)} {F : Y (G K k) (AdelicRowVector K (Fin k)) → ℂ} {Φ : X (AdeleRingProduct K) k → ℂ}
end CyclicBaseChange.E.MatrixLatticeSumBound
end
end

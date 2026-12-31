import Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.SchwartzBruhatCalculus
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.PartialFourierSchwartz
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.PartialFourierSchwartz
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em fin den_cpt den_one)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι] {v : Pl K}
variable {j : ℕ}
theorem integrable_of_isAdelicSchwartzBruhat₂ {Φ : AdelicRowVector K ι → ℂ} (hΦ : IsAdelicSchwartzBruhat Φ) : Integrable Φ (μV K ι) := by
  obtain ⟨L, L0, h⟩ := (sch_iff_isSchwartzBruhatWithBounds Φ).1 hΦ
  obtain ⟨N, hN⟩ := exists_nat_gt (RankinSelbergTheory.nd K ι)
  obtain ⟨M, hM⟩ := h 0 N
  exact ((RankinSelbergTheory.wt_int L0 hN).const_mul M).mono' (isSchwartzBruhatWithBounds_cont L0 hM).aestronglyMeasurable (.of_forall (isSchwartzBruhatWithBounds_bd hM))
end CyclicBaseChange.E.PartialFourierSchwartz
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.PartialFourierSchwartz
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em fin den_cpt den_one)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι] {v : Pl K}
variable {j : ℕ}
theorem int_mul {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [OpensMeasurableSpace α] {μ : Measure α} {f w : α → ℂ} (hf : Integrable f μ) (hw : Continuous w) (hb : ∀ x, ‖w x‖ ≤ 1) :
    Integrable (fun x => f x * w x) μ :=
  hf.norm.mono' (hf.aestronglyMeasurable.mul hw.aestronglyMeasurable) (.of_forall fun x => by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hb x))
end CyclicBaseChange.E.PartialFourierSchwartz
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.PartialFourierSchwartz
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em fin den_cpt den_one)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι] {v : Pl K}
variable {j : ℕ}
section loc
abbrev Y2 (v : Pl K) (j : ℕ) := (Fin j → Fv K v) × (Fin j → Fv K v)
def mv (v : Pl K) (j : ℕ) : Measure (Y2 v j) := (SymplecticTransfer.integralVectorHaar j v).prod (SymplecticTransfer.integralVectorHaar j v)
instance : (mv v j).IsAddHaarMeasure := by
  unfold mv
  exact Measure.prod.instIsAddHaarMeasure _ _
end loc
end CyclicBaseChange.E.PartialFourierSchwartz
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
open PartialFourierSchwartz
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar)
theorem schLib : SchwartzBruhatCalculus :=
  ⟨fun K _ _ ι _ _ => ⟨PartialFourierSchwartz.sch_iff_isSchwartzBruhatWithBounds, fun L m N M Φ L0 h => ⟨PartialFourierSchwartz.isSchwartzBruhatWithBounds_cont L0 h, PartialFourierSchwartz.isSchwartzBruhatWithBounds_bd h⟩, fun Φ Φ' => PartialFourierSchwartz.isAdelicSchwartzBruhat_add₂,
    fun c Φ => PartialFourierSchwartz.isAdelicSchwartzBruhat_smul₂ c, fun S g Φ hg h => PartialFourierSchwartz.isAdelicSchwartzBruhat_tensor_of_away hg h⟩, fun K _ _ j x Φ => PartialFourierSchwartz.isAdelicSchwartzBruhat_comp_act x⟩
end CyclicBaseChange.E
end
end

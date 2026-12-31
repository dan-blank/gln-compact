import Functoriality.SmallRank.AutomorphicForms.GenericTransfer.ShahidiLocalCoefficient
import ForMathlib.Compatibility.ShortNames
import Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
import Functoriality.SmallRank.AutomorphicForms.FlathNumberField.HilbertSpace
import Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
section
open NumberField Matrix MeasureTheory Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace KFiniteVectors
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp SymmetricPowerDeduction
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
variable {K : TotallyRealSubfield} {N : ℕ}
instance (priority := high) giMeas : MeasurableSpace (RP K.K → GL (Fin N) ℝ) := borel _
end KFiniteVectors
end
end
section
open NumberField Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace KFiniteVectors.SmoothedCuspBound
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp SymmetricPowerDeduction LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField
open LocalHarmonicAnalysis.CuspFormDecay (Ker)
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {K : TotallyRealSubfield} {N : ℕ}
theorem exists_contDiff_extension {α : GL (Fin N) ℝ → ℂ} (h : SmoothG α) (hs : HasCompactSupport α) :
    ∃ a : (Fin N → Fin N → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) a ∧ ∀ g, α g = a fun i j => g.val i j := by
  obtain ⟨F, h1, h2⟩ := h
  have ho : IsOpen {x : Fin N → Fin N → ℝ | (Matrix.of x).det ≠ 0} :=
    isOpen_ne_fun (Continuous.matrix_det (A := fun x : Fin N → Fin N → ℝ => Matrix.of x) continuous_id) continuous_const
  refine ⟨{x : Fin N → Fin N → ℝ | (Matrix.of x).det ≠ 0}.indicator F, contDiff_iff_contDiffAt.2 fun x => ?_,
    fun g => by rw [indicator_of_mem (by exact g.det_ne_zero), h2]⟩
  by_cases hx : (Matrix.of x).det = 0
  · have hc := (hs.isCompact.image (f := fun g : GL (Fin N) ℝ => fun i j => g.val i j)
      (continuous_pi fun i => continuous_pi fun j => SymplecticTransfer.gl_entry_cont i j)).isClosed
    refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [hc.isOpen_compl.mem_nhds (x := x) (by rintro ⟨g, -, rfl⟩; exact g.det_ne_zero hx)] with y hy
    refine indicator_apply_eq_zero.2 fun h0 => ?_
    exact (h2 (GeneralLinearGroup.mkOfDetNeZero (of y) h0)).symm.trans
      (image_eq_zero_of_notMem_tsupport fun h => hy ⟨_, h, rfl⟩)
  · refine (h1.contDiffAt (ho.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds hx] with y hy using indicator_of_mem hy _
abbrev RealPlacesGL (K : TotallyRealSubfield) (N : ℕ) := RP K.K → GL (Fin N) ℝ
instance : BorelSpace (RealPlacesGL K N) := ⟨rfl⟩
end KFiniteVectors.SmoothedCuspBound
end
end

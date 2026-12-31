import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.Lemmas
import AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.MatrixMeasures.DiagonalAndTransvections

open MeasureTheory Matrix Set
open scoped ENNReal NNReal

noncomputable section
namespace WeightedShifting.MatrixNormsChangeOfVariables
open GeneralLinearForms.GodementJacquet.LocalFieldLinearChange (measurePreserving_transvection_mulVec₂)

variable {K : Type} [NormedField K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

theorem cont_mulVec {ι : Type} [Fintype ι] (M : Matrix ι ι K) : Continuous (fun x : ι → K => M *ᵥ x) :=
  Continuous.matrix_mulVec continuous_const continuous_id

theorem vec_map {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Measure K) [SigmaFinite μ] [μ.IsAddRightInvariant]
    (hs : ∀ a : K, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal ‖a‖⁻¹ • μ) (M : Matrix ι ι K) (hM : det M ≠ 0) :
    (Measure.pi fun _ : ι => μ).map (M *ᵥ ·) = ENNReal.ofReal ‖det M‖⁻¹ • Measure.pi fun _ => μ := by
  apply diagonal_transvection_induction_of_det_ne_zero _ M hM
  · intro D hD
    exact GeneralLinearForms.GodementJacquet.LocalFieldLinearChange.diag_map' μ hs hD
  · intro t
    rw [(measurePreserving_transvection_mulVec₂ μ t).map_eq, TransvectionStruct.det, norm_one, inv_one, ENNReal.ofReal_one, one_smul]
  · intro A B hA hB IHA IHB
    have e : (fun x => (A * B) *ᵥ x) = (fun x => A *ᵥ x) ∘ (fun x => B *ᵥ x) := by
      funext x; simp [mulVec_mulVec]
    rw [e, ← Measure.map_map (GeneralLinearForms.GodementJacquet.LocalFieldLinearChange.cont_mulVec A).measurable (GeneralLinearForms.GodementJacquet.LocalFieldLinearChange.cont_mulVec B).measurable, IHB, map_smul' _ _ (GeneralLinearForms.GodementJacquet.LocalFieldLinearChange.cont_mulVec A).measurable, IHA,
      smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.2 (norm_nonneg _)), det_mul, norm_mul, _root_.mul_inv, mul_comm]

theorem perm_mp {α : Type} [Fintype α] (ν : Measure K) [SigmaFinite ν] (σ : Equiv.Perm (α × α)) :
    MeasurePreserving (fun (x : α → α → K) i k => x (σ (i, k)).1 (σ (i, k)).2) (Measure.pi fun _ : α => Measure.pi fun _ : α => ν)
      (Measure.pi fun _ : α => Measure.pi fun _ : α => ν) := by
  have hT : Measurable (fun (x : α → α → K) i k => x (σ (i, k)).1 (σ (i, k)).2) := by fun_prop
  refine ⟨hT, ?_⟩
  refine (Measure.pi_eq_generateFrom (C := fun _ => Set.pi univ '' Set.pi univ fun _ => {s : Set K | MeasurableSet s})
    (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun _ => Measure.FiniteSpanningSetsIn.pi fun _ => ν.toFiniteSpanningSetsIn) fun s hs => ?_).symm
  choose t ht hst using hs
  have hm : ∀ b a, MeasurableSet (t b a) := fun b a => ht b a (mem_univ a)
  have e : ((fun (x : α → α → K) i k => x (σ (i, k)).1 (σ (i, k)).2) ⁻¹' Set.pi univ s) =
      Set.pi univ fun a => Set.pi univ fun b => t (σ.symm (a, b)).1 (σ.symm (a, b)).2 := by
    ext x
    simp only [← hst, mem_preimage, mem_pi, mem_univ, forall_true_left]
    exact ⟨fun h a b => by simpa using h (σ.symm (a, b)).1 (σ.symm (a, b)).2, fun h i k => by simpa using h (σ (i, k)).1 (σ (i, k)).2⟩
  rw [Measure.map_apply hT (MeasurableSet.univ_pi fun b => by rw [← hst b]; exact MeasurableSet.univ_pi (hm b)), e,
    Measure.pi_pi]
  simp_rw [Measure.pi_pi, ← hst, Measure.pi_pi]
  rw [← Fintype.prod_prod_type', ← Fintype.prod_prod_type']
  exact Equiv.prod_comp σ.symm fun p => ν (t p.1 p.2)

end WeightedShifting.MatrixNormsChangeOfVariables

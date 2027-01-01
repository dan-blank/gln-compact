import AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealInducedVectors.UnitOfMatrix

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConvolutionRealPlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {n : ℕ}

theorem ent_le {ι : Type} [Fintype ι] (F : ι → ι → ℝ) (hF : ∀ a b, 0 ≤ F a b) (a b : ι) : F a b ≤ ∑ a, ∑ b, F a b :=
  (Finset.single_le_sum (f := fun b => F a b) (fun _ _ => hF a _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, F a b) (fun _ _ => Finset.sum_nonneg fun _ _ => hF _ _) (Finset.mem_univ a))

theorem exists_one_le_entryBound₂ (z : GL (Fin n) ℝ) : ∃ C, 1 ≤ C ∧ HasEntriesBoundedBy C z := by
  refine ⟨1 + ∑ a, ∑ b, (‖z.val a b‖ + ‖z.inv a b‖), le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity), fun a b => ⟨?_, ?_⟩⟩
  · have := ent_le (fun a b => ‖z.val a b‖ + ‖z.inv a b‖) (fun _ _ => by positivity) a b
    linarith [norm_nonneg (z.inv a b)]
  · have := ent_le (fun a b => ‖z.val a b‖ + ‖z.inv a b‖) (fun _ _ => by positivity) a b
    linarith [norm_nonneg (z.val a b)]



end GeneralLinearForms.GodementJacquet.ConvolutionRealPlace

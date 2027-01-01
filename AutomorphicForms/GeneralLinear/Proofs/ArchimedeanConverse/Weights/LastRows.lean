import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Weights.UnipotentParts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseWeightClass
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.TranslateSumWhittakerCoefficient (cS_spec)
open GeneralLinearForms.Proofs₂.FiniteWhittakerFunction (cS_mul cS_on)
open GeneralLinearForms.Proofs₂.ConverseMirabolicTranslates (near_of fb lastRow_mul₃)
open GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance (exists_adelicGL_truncation)
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (uni_jFin sup_jFin dif_iff)
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem scale (B : AdeleComponentProperties k) (T : Finset (Pl k)) (s : Finset (G k m)) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ s, ∀ (h : G k m), ∀ v ∈ T, ∀ C : ℝ, 0 ≤ C →
    (∀ j, ‖lastRow₄ (gv v (h * x)) j‖ ≤ C) → ∀ i, ‖lastRow₄ (gv v h) i‖ ≤ C * D := by
  obtain ⟨D, hD0, hD⟩ := fb T (fun v (p : s × Fin m × Fin m) => ‖(gv v p.1.1⁻¹).val p.2.1 p.2.2‖) fun _ _ => norm_nonneg _
  refine ⟨D, hD0, fun x hx h v hv C hC hh i => ?_⟩
  have e : gv v h = gv v (h * x) * gv v x⁻¹ := by rw [← map_mul, mul_inv_cancel_right]
  rw [e, lastRow_mul₃]
  refine GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound.sum_le B v _ _ (by positivity) fun j _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hh j) (hD v hv (⟨x, hx⟩, j, i)) (norm_nonneg _) hC

theorem continuous_lastRow₂ {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] : Continuous fun g : GL (Fin m) R => lastRow₄ g := by
  unfold lastRow₄ lastEntry
  refine continuous_finsetSum _ fun a _ => ?_
  split_ifs
  · exact continuous_pi fun j => (Units.continuous_val (M := Matrix (Fin m) (Fin m) R)).matrix_elem a j
  · exact continuous_const

end GeneralLinearForms.Proofs₂.ConverseWeightClass

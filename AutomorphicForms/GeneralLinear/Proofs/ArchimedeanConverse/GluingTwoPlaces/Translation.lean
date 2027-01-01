import AutomorphicForms.GeneralLinear.ArchimedeanConverse.FiniteFunctionalEquation
import AutomorphicForms.GeneralLinear.ArchimedeanParameters.RamifiedTwist
import AutomorphicForms.GeneralLinear.EigenvectorFromZeros.HeckePolynomials
import AutomorphicForms.GeneralLinear.SatakeSystems.SatakeHeights
import AutomorphicForms.GeneralLinear.ArchimedeanConverse.Gluing
import AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealComponents.AdditiveCharacterProduct
import AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.DualWeight
import AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.Reindexing
import AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.IwasawaEntryBound
import AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.Smoothing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSeriesGluing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem modulus_mul₄ {S : Set (Pl k)} {M M' : (Ad k)ˣ} (h : IsModulus₂ S M) (h' : IsModulus₂ S M') : IsModulus₂ S (M * M') := by
  refine ⟨by rw [Units.val_mul, map_mul, h.1, h'.1, mul_one], fun v => ?_, fun v hv => ?_⟩
  · rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_one₀ (h.2.1 v) (norm_nonneg _) (h'.2.1 v)
  · rw [Units.val_mul, map_mul, norm_mul, h.2.2 v hv, h'.2.2 v hv, mul_one]

theorem modulus_one₃ (S : Set (Pl k)) : IsModulus₂ S (1 : (Ad k)ˣ) :=
  ⟨by simp, fun v => by simp, fun v _ => by simp⟩

theorem modulus_pow₄ {S : Set (Pl k)} {M : (Ad k)ˣ} (h : IsModulus₂ S M) (j : ℕ) : IsModulus₂ S (M ^ j) := by
  induction j with
  | zero => rw [pow_zero]; exact modulus_one₃ S
  | succ j ih => rw [pow_succ]; exact modulus_mul₄ ih h

theorem modulus_mono₄ {S S' : Set (Pl k)} (hs : S ⊆ S') {M : (Ad k)ˣ} (h : IsModulus₂ S M) : IsModulus₂ S' M :=
  ⟨h.1, h.2.1, fun v hv => h.2.2 v fun h' => hv (hs h')⟩

theorem exM (hb : AdeleComponentProperties k) (T : Finset (Pl k)) (ε : ℝ) (e0 : 0 < ε) : ∃ M : (Ad k)ˣ, IsModulus₂ T M ∧ ∀ v ∈ T, ‖pv v M.val‖ < 1 ∧ ‖pv v M.val‖ ≤ ε := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, modulus_one₃ _, by simp⟩
  | insert v T _ ih =>
    obtain ⟨M, hM, h⟩ := ih
    obtain ⟨w, hw, hw1⟩ := GeneralLinearForms.Proofs₂.ForcedZeroSmoothing.mod_v' hb v
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one e0 hw1
    have hwj : IsModulus₂ (↑(insert v T) : Set (Pl k)) (w ^ (j + 1)) := modulus_pow₄ (modulus_mono₄ (by simp) hw) _
    refine ⟨M * w ^ (j + 1), modulus_mul₄ (modulus_mono₄ (by simp) hM) hwj, fun v' hv' => ?_⟩
    rw [Units.val_mul, map_mul, norm_mul]
    by_cases e : v' = v
    · subst e
      have h1 : ‖pv v' (w ^ (j + 1)).val‖ ≤ ‖pv v' w.val‖ ^ j * ‖pv v' w.val‖ := by
        rw [Units.val_pow_eq_pow_val, map_pow, norm_pow, pow_succ]
      have h2 : ‖pv v' w.val‖ ^ j * ‖pv v' w.val‖ ≤ ‖pv v' w.val‖ ^ j := mul_le_of_le_one_right (by positivity) hw1.le
      have h3 : ‖pv v' w.val‖ ^ j * ‖pv v' w.val‖ < 1 :=
        (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw1.le)).trans_lt hw1
      have h4 := hM.2.1 v'
      constructor
      · exact (mul_le_of_le_one_left (norm_nonneg _) h4).trans_lt (h1.trans_lt h3)
      · exact (mul_le_of_le_one_left (norm_nonneg _) h4).trans (h1.trans (h2.trans hj.le))
    · have hT : v' ∈ T := (Finset.mem_insert.1 hv').resolve_left e
      have h4 := hwj.2.1 v'
      exact ⟨(mul_le_of_le_one_right (norm_nonneg _) h4).trans_lt (h v' hT).1, (mul_le_of_le_one_right (norm_nonneg _) h4).trans (h v' hT).2⟩

end GeneralLinearForms.Proofs₂.WhittakerSeriesGluing

import AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.WhittakerSumBounds

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareSumExpansion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] {m n : ℕ} {T : Finset (Pl k)} {M : (Ad k)ˣ}

theorem congruent_of_localComponent_eq {g h : G k n} (e : ∀ v ∈ T, gv v g = gv v h) (hg : Cong T M g) : Cong T M h := by
  intro v hv
  rw [← e v hv]; exact hg v hv

theorem phi_ex (hw : CongruenceSubgroupWeakApproximation) (u : G k n → ℂ)
    (hK : ∀ δ, Cong T M (rat δ : G k n) → ∀ x, u (rat δ * x) = u x) :
    ∃ Φ : G k n → ℂ, ∀ g γ, Cong T M (rat γ * g) → Φ g = u (rat γ * g) := by
  obtain ⟨-, -, h⟩ := hw k n T M
  refine ⟨fun g => u (rat (h g).1.choose * g), fun g γ hγ => ?_⟩
  have h0 := (h g).1.choose_spec
  set γ0 := (h g).1.choose
  have e : (rat (γ0 * γ⁻¹) : G k n) = (rat γ0 * g) * (rat γ * g)⁻¹ := by
    rw [map_mul, map_inv]; group
  have hP : Cong T M (rat (γ0 * γ⁻¹) : G k n) := by
    rw [e]; exact ((h _).2 h0).2 _ ((h _).2 hγ).1
  have := hK _ hP (rat γ * g)
  rw [e, inv_mul_cancel_right] at this
  exact this

section
variable (hw : CongruenceSubgroupWeakApproximation) {u Φ : G k n → ℂ} (hΦ : ∀ g γ, Cong T M (rat γ * g) → Φ g = u (rat γ * g))
include hw hΦ

theorem phi_inv : IsInvariantRationalUnipotentFromRow n Φ := by
  intro γ g _
  obtain ⟨γ', h'⟩ := ((hw k n T M).2.2 (rat γ * g)).1
  rw [hΦ _ γ' h', hΦ g (γ' * γ) (by rw [map_mul, mul_assoc]; exact h'), map_mul, mul_assoc]

end

end GeneralLinearForms.Proofs₂.PoincareSumExpansion

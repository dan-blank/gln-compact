import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.Reduction
import AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.ApproximateHomomorphism
import AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.Reduction
import AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.ResidueTorsion
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

section A
variable {l : ℕ} [Fact l.Prime]

theorem norm_prime_padicComplex₂ : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
  have h : ((l : ℚ_[l]) : ℂ_[l]) = (l : ℂ_[l]) := by simp
  rw [← h, PadicComplex.norm_extends', Padic.norm_p]

theorem Gk_inv₂ {k : FinitePadicSubfield l} {σ : Au l} (h : IsIsometryFixingField k σ) : IsIsometryFixingField k σ⁻¹ :=
  ⟨PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.iso_inv h.1, fun c hc => by
    have e := h.2 c hc
    calc σ⁻¹ c = σ⁻¹ (σ c) := by rw [e]
      _ = c := σ.symm_apply_apply c⟩

theorem nearHom_of_isometry (τ' : Au l) (hτ : ∀ z, ‖τ' z‖ = ‖z‖) {ρ : ℝ} (hρ0 : 0 ≤ ρ) : IsApproximateHom (⇑τ') ρ := by
  refine ⟨by simp [hρ0], fun x y hx hy => ⟨?_, ?_, ?_⟩⟩
  · rw [hτ]; exact le_max_left _ _
  · simp [map_add, hρ0]
  · simp [map_mul, hρ0]
end A

section C
variable {l : ℕ} [Fact l.Prime]

theorem Ob_mem_and_norm_le_one {k : FinitePadicSubfield l} (c : IntegerSubring₃ k) : c.1 ∈ k.1 ∧ ‖c.1‖ ≤ 1 := by
  obtain ⟨c, hc⟩ := c
  induction hc using Subring.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨k.1.zero_mem, by simp⟩
  | one => exact ⟨k.1.one_mem, by simp⟩
  | add x y _ _ hx hy => exact ⟨k.1.add_mem hx.1 hy.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx.2 hy.2)⟩
  | neg x _ hx => exact ⟨k.1.neg_mem hx.1, by rw [norm_neg]; exact hx.2⟩
  | mul x y _ _ hx hy => exact ⟨k.1.mul_mem hx.1 hy.1, by rw [norm_mul]; exact mul_le_one₀ hx.2 (norm_nonneg _) hy.2⟩
end C

end PadicSections.G.LocalCurveModels

import Mathlib
import AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.Reduction
noncomputable section
namespace PadicSections.G.ArtinSchreierPicard.FrobeniusLiftFixingFiniteSet
open Classical PadicSections.G.SectionDatumSenTheory PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction

variable {l : ℕ} [Fact l.Prime]

theorem iso_pow {σ : Au l} (h : Iso σ) (n : ℕ) (z : ℂ_[l]) : ‖(σ ^ n) z‖ = ‖z‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', show (σ * σ ^ n) z = σ ((σ ^ n) z) from rfl, h, ih]

theorem frob_pow {σ : Au l} {f : ℕ} (h : Iso σ) (hσ : ∀ c : ℂ_[l], ‖c‖ ≤ 1 → ‖σ c - c ^ l ^ f‖ < 1)
    (n : ℕ) (x : ℂ_[l]) (hx : ‖x‖ ≤ 1) : ‖(σ ^ (n + 1)) x - x ^ l ^ ((n + 1) * f)‖ < 1 := by
  induction n with
  | zero => simpa using hσ x hx
  | succ n ih =>
    have hy : ‖(σ ^ (n + 1)) x‖ ≤ 1 := by rw [iso_pow h]; exact hx
    have hz : ‖x ^ l ^ ((n + 1) * f)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
    have e : (σ ^ (n + 1 + 1)) x - x ^ l ^ ((n + 1 + 1) * f) =
        (σ ((σ ^ (n + 1)) x) - ((σ ^ (n + 1)) x) ^ l ^ f) +
        (((σ ^ (n + 1)) x) ^ l ^ f - (x ^ l ^ ((n + 1) * f)) ^ l ^ f) := by
      rw [← pow_mul, ← pow_add, show (n + 1 + 1) * f = (n + 1) * f + f by ring,
        pow_succ' σ (n + 1)]
      show σ ((σ ^ (n + 1)) x) - _ = _
      ring
    rw [e]
    exact lt_add (hσ _ hy) (pw hy hz ih _)

end PadicSections.G.ArtinSchreierPicard.FrobeniusLiftFixingFiniteSet

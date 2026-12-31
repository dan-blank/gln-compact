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

end PadicSections.G.ArtinSchreierPicard.FrobeniusLiftFixingFiniteSet

import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionGalois.ResidueAction

noncomputable section
namespace PadicSections
namespace G

section
variable {F M L T : Type} [Field F] [Field M] [Algebra F M] [Field L] [Field T] [Algebra L T]
  (B : ValuationSubring M) (r : B →+* T)
  (hB : ∀ (σ : M ≃ₐ[F] M) (x : M), σ x ∈ B ↔ x ∈ B)
  (hr : ∀ b : B, r b = 0 ↔ B.valuation (b : M) < 1) (hrs : Function.Surjective r)

theorem residueActionRingHom_mul (σ τ : M ≃ₐ[F] M) (t : T) :
    ResidueActionRingHom B r hB hr hrs σ (ResidueActionRingHom B r hB hr hrs τ t) =
      ResidueActionRingHom B r hB hr hrs (σ * τ) t := by
  obtain ⟨b, rfl⟩ := hrs t
  rw [residueActionRingHom_r, residueActionRingHom_r, residueActionRingHom_r]
  rfl

theorem residueActionRingHom_one (t : T) : ResidueActionRingHom B r hB hr hrs 1 t = t := by
  obtain ⟨b, rfl⟩ := hrs t
  rw [residueActionRingHom_r]
  rfl

variable (j : L →+* F)
  (hrL : ∀ a : L, ∃ h : algebraMap F M (j a) ∈ B, r ⟨_, h⟩ = algebraMap L T a)

end

end G
end PadicSections

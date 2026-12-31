import ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.OfComplexes
import ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.Hypotheses
import ArtinConjecture.SolubleLayers.FittingIdeals.Complexes.Main
import ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.Main
import ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.StalkQuasiIsomorphism
import ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.StalkSheaf
import ArtinConjecture.SolubleLayers.FittingIdeals.Lagrangian.Main
import ArtinConjecture.SolubleLayers.FittingIdeals.Complexes.CohenMacaulayCoefficients
import ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.PrincipalRing

namespace ArtinSoluble.R

open IsLocalRing Iwasawa

variable {p : ℕ} [Fact p.Prime] {D : Setting p}

theorem Main.eq_zero_of_forms (X : Slice D) (ℭ : Type) [CommRing ℭ] [Algebra (Iwasawa X.Λ D.Γ) ℭ]
    [CA.IsBigCM (Iwasawa X.Λ D.Γ) ℭ] (c : ℭ) (h : ∀ ℓ : ℭ →ₗ[Iwasawa X.Λ D.Γ] Iwasawa X.Λ D.Γ, ℓ c = 0) : c = 0 := by
  let f := ResidueField.map (algebraMap X.Λ (Iwasawa X.Λ D.Γ))
  have := charP_of_injective_ringHom f.injective p
  have := IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective f ⟨f.injective, residue_surjective.forall.2 fun a =>
    ⟨residue _ (aug _ _ a), (ResidueField.map_residue _ _).trans
      (Ideal.Quotient.eq.2 (Main.mem_maximalIdeal_of_aug (by simp)))⟩⟩)
  exact CA.IsBigCM.eq_zero_of_forms _ ℭ p c h

end ArtinSoluble.R

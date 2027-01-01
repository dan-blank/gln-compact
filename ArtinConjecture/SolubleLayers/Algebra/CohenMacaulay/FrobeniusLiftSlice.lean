import ArtinConjecture.SolubleLayers.Algebra.Normality.Nagata
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CohenStructure
namespace ArtinSoluble.CA
open IsLocalRing

theorem residue_bijective {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [IsAlgClosed (ResidueField R)]
    (f : R →+* S) (hf : ((residue S).comp f).Finite) : ∃ _ : IsLocalHom f, Function.Bijective (ResidueField.map f) := by
  have := Ideal.bot_isMaximal (K := ResidueField S)
  have hk := eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ hf.to_isIntegral ⊥)
  have : IsLocalHom f := ⟨fun a h => by_contra fun ha => (h.map (residue S)).ne_zero (hk.ge ha)⟩
  exact ⟨this, IsAlgClosed.ringHom_bijective_of_isIntegral _ (.tower_top (residue R) _ hf.to_isIntegral)⟩

end ArtinSoluble.CA

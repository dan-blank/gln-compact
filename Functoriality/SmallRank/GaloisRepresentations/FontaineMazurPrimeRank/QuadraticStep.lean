import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.BigResidualImageStatement
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.SolubleTowers
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.F.QuadraticStepLemmas
open PolarisedDeformation DworkFamily DworkFamily.GaloisDataAscent

lemma pcr_of_local_le_gal {l n : ℕ} [Fact l.Prime] {L L1 : Fld} {P : Ideal Zb} {r : Rep n (Ol l)}
    (fd : FiniteDimensional ℚ L1) (s : loc L P ≤ Gal L1) (h : PadicHodge.D.IsPotentiallyCrystalline₂ L P r) : PadicHodge.D.IsPotentiallyCrystalline₂ L1 P r := by
  obtain ⟨k, le, fk, c⟩ := h
  haveI := fk
  have e : loc (k ⊔ L1) P = loc k P := loc_eq le_sup_left fun g hg =>
    FieldExtensionAscent.sup_mem hg.2 (s (BrauerDescentCMFields.loc_anti le P hg))
  exact ⟨k ⊔ L1, le_sup_right, inferInstance, cris_up inferInstance e c⟩

lemma finI_of_le {l n : ℕ} [Fact l.Prime] {L L1 : Fld} {r : Rep n (Ol l)} (le : L ≤ L1) (h : AutomorphyLifting.HasFiniteInertiaImageAwayFromEll L r) :
    AutomorphyLifting.HasFiniteInertiaImageAwayFromEll L1 r := fun P hm hl => by
  obtain ⟨N, fN, hN⟩ := h P hm hl
  exact ⟨N, fN, fun g hg => hN g ⟨⟨hg.1.1, Gal_anti le hg.1.2⟩, hg.2⟩⟩

lemma hom_red {l n : ℕ} [Fact l.Prime] {H : Subgroup G} {R : Rep n (Ol l)} (h : IsRep H R) :
    IsHom H (red R) := fun a ha b hb => by
  simp only [red, h.1 a ha b hb, map_mul]

lemma isRep_tw_inv {l n : ℕ} [Fact l.Prime] {H : Subgroup G} {R : Rep n (Ol l)} {ψ : G → (Ol l)ˣ}
    (h : IsRep H R) (c : IsRep H (c1 ψ)) : IsRep H (TensorProductLifting.tw R fun g => (ψ g)⁻¹) :=
  AutomorphicRepresentationsGL.rep_tw h (WeilDeligneTheory.A.isWeilCharacter_inv (TensorProductLifting.isRep_diagonalCharacters_iff.1 c 0))

end DworkFamily.F.QuadraticStepLemmas

end
end

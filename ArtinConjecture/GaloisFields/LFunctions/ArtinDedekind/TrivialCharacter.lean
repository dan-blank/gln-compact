import ArtinConjecture.GaloisFields.Statements.LocalConstants.InducedCharacterStatements
import ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.AuxiliaryCharacters
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeCharacterPrescribedSatake
open ArtinGaloisProofs.HeckeCharacterOfForm ArtinGaloisProofs.e_markers
variable {F : Type} [Field F] [NumberField F]

theorem exists_one (hHk : ArtinGalois.LocalGlobalCompatibilityInputs.HeckeCharacterRankOneForm) :
    ∃ η : RamanujanSelberg.Form F, η.n = 1 ∧ ArtinGalois.Aut.Sph η.φ ∧ ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum η) 1 := by
  have hχ : ArtinGalois.LocalGlobalCompatibilityInputs.IsUnitaryHeckeCharacter₇ (1 : (RamanujanSelberg.Ad F)ˣ →* Circle) := ⟨continuous_const, fun _ => rfl⟩
  obtain ⟨hcusp, hsph⟩ := (hHk F).1 1 hχ
  have hcusp : RamanujanSelberg.IsCuspForm (toG (1 : (RamanujanSelberg.Ad F)ˣ →* Circle)) := hcusp
  refine ⟨⟨1, Nat.one_pos, toG 1, hcusp⟩, rfl, hsph, Eventually.of_forall fun v m _ => ?_⟩
  obtain ⟨a, ha⟩ := sat_of_triv (1 : (RamanujanSelberg.Ad F)ˣ →* Circle) v fun k _ => rfl
  obtain ⟨y, rfl⟩ := Multiset.card_eq_one.1 ha.1
  obtain ⟨π, hπ⟩ := ArtinGaloisProofs.e_tw.exists_unif v
  have he := sat_char (χ := (1 : (RamanujanSelberg.Ad F)ˣ →* Circle)) (φ := toG 1) (fun g => by simp [toG]) (by simp [toG]) ha π hπ
  simp [Multiset.esymm, Multiset.powersetCard_one] at he
  subst he
  show ArtinGalois.Pair.ps (ArtinGalois.Pair.sat _ v) m = 1
  rw [ArtinGaloisProofs.e_tw.sat_eq hcusp.ne ha]
  simp [ArtinGalois.Pair.ps]

end ArtinGaloisProofs.HeckeCharacterPrescribedSatake

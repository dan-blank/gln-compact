import Mathlib
import AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.NormCriterion
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Axioms

noncomputable section

namespace PadicSections
namespace G
namespace QuotientSectionOrbits

open InducedModuleAugmentationCriterion

variable {l : ℕ} (D : SdDatum l) (N : Subgroup (DatumQuotientGroup D)) [N.Normal]

local notation3 "ρ " g:max => ((QuotientGroup.mk' (sdJ D) g : DatumQuotientGroup D) : DatumQuotientGroup D ⧸ N)
local notation3 "NP" => N.comap (QuotientGroup.mk' (sdJ D))

def sec (y : DatumQuotientGroup D ⧸ N) : D.E := Quotient.out (Quotient.out y : DatumQuotientGroup D)

theorem sec_spec (y : DatumQuotientGroup D ⧸ N) : ρ (sec D N y) = y := by
  unfold sec
  rw [QuotientGroup.mk'_apply, QuotientGroup.out_eq', QuotientGroup.out_eq']

theorem fin (hN : IsOpen (N : Set (DatumQuotientGroup D))) : Finite (DatumQuotientGroup D ⧸ N) :=
  Subgroup.quotient_finite_of_isOpen N hN

theorem isOpen_preimage_subgroup (hN : IsOpen (N : Set (DatumQuotientGroup D))) : IsOpen ((NP : Subgroup D.E) : Set D.E) :=
  hN.preimage QuotientGroup.continuous_mk

theorem rho_one_iff (x : D.E) : ρ x = 1 ↔ x ∈ NP := by
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_comap]

theorem rho_mul (x y : D.E) : ρ (x * y) = ρ x * ρ y := by
  rw [map_mul, QuotientGroup.mk_mul]

def st : Setoid (Option (Fin D.r) × D.E) where
  r := definesSamePlace (sdGen D) NP
  iseqv := by
    refine ⟨fun x => ⟨rfl, 1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp⟩, ?_, ?_⟩
    · rintro x y ⟨h1, h, hh, z, hz, e⟩
      refine ⟨h1.symm, h⁻¹, Subgroup.inv_mem _ hh, z⁻¹, ?_, ?_⟩
      · rw [← h1]; exact Subgroup.inv_mem _ hz
      · rw [e]; group
    · rintro x y w ⟨h1, h, hh, z, hz, e⟩ ⟨h1', h', hh', z', hz', e'⟩
      refine ⟨h1.trans h1', h' * h, Subgroup.mul_mem _ hh' hh, z * z', ?_, ?_⟩
      · exact Subgroup.mul_mem _ hz (by rw [h1]; exact hz')
      · rw [e', e]; group

theorem hrep (q : Quotient (st D N)) :
    ∃ p : Option (Fin D.r) × (DatumQuotientGroup D ⧸ N), Quotient.mk (st D N) (p.1, (sec D N p.2)⁻¹) = q := by
  induction q using Quotient.inductionOn with
  | h x =>
    refine ⟨(x.1, (ρ x.2)⁻¹), Quotient.sound ?_⟩
    show definesSamePlace (sdGen D) NP _ _
    refine ⟨rfl, x.2 * sec D N (ρ x.2)⁻¹, ?_, 1, Subgroup.one_mem _, by group⟩
    rw [← rho_one_iff, rho_mul, sec_spec, mul_inv_cancel]

def placeRepresentative (q : Quotient (st D N)) : Option (Fin D.r) × D.E :=
  ((Classical.choose (hrep D N q)).1, (sec D N (Classical.choose (hrep D N q)).2)⁻¹)

theorem rep_class (q : Quotient (st D N)) : Quotient.mk (st D N) (placeRepresentative D N q) = q :=
  Classical.choose_spec (hrep D N q)

theorem finite_place_quotient (hN : IsOpen (N : Set (DatumQuotientGroup D))) : Finite (Quotient (st D N)) := by
  have := fin D N hN
  exact Finite.of_surjective (fun p : Option (Fin D.r) × (DatumQuotientGroup D ⧸ N) =>
    Quotient.mk (st D N) (p.1, (sec D N p.2)⁻¹)) (hrep D N)

open Classical in
def PlaceRepresentativeSystem (hN : IsOpen (N : Set (DatumQuotientGroup D))) : Finset (Option (Fin D.r) × D.E) :=
  @Finset.image _ _ _ (placeRepresentative D N) (@Finset.univ _ (@Fintype.ofFinite _ (finite_place_quotient D N hN)))

theorem mem_placeRepresentatives_iff (hN : IsOpen (N : Set (DatumQuotientGroup D))) (x : Option (Fin D.r) × D.E) :
    x ∈ PlaceRepresentativeSystem D N hN ↔ ∃ q, placeRepresentative D N q = x := by
  classical
  unfold PlaceRepresentativeSystem
  rw [Finset.mem_image]
  simp

theorem sdReps_placeRepresentatives (hN : IsOpen (N : Set (DatumQuotientGroup D))) : sdReps (sdGen D) NP (PlaceRepresentativeSystem D N hN) := by
  constructor
  · intro x
    refine ⟨placeRepresentative D N (Quotient.mk (st D N) x), (mem_placeRepresentatives_iff D N hN _).2 ⟨_, rfl⟩, ?_⟩
    exact Quotient.exact (rep_class D N _)
  · intro y hy y' hy' hyy
    obtain ⟨q, rfl⟩ := (mem_placeRepresentatives_iff D N hN _).1 hy
    obtain ⟨q', rfl⟩ := (mem_placeRepresentatives_iff D N hN _).1 hy'
    have : Quotient.mk (st D N) (placeRepresentative D N q) = Quotient.mk (st D N) (placeRepresentative D N q') :=
      Quotient.sound hyy
    rw [rep_class, rep_class] at this
    rw [this]

theorem rep_near (q : Quotient (st D N)) (x : Option (Fin D.r) × D.E)
    (hq : Quotient.mk (st D N) x = q) : definesSamePlace (sdGen D) NP (placeRepresentative D N q) x := by
  subst hq; exact Quotient.exact (rep_class D N _)

end QuotientSectionOrbits
end G
end PadicSections

end

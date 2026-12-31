import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.MarkedGroups.CharacterValueAtPlace

noncomputable section

namespace PadicSections
namespace G
namespace PlaceRepresentativeSums

open QuotientSectionOrbits CharacterValueAtPlace

variable {l : ℕ} (D : SdDatum l)

theorem definesSamePlace_mono {N N' : Subgroup (DatumQuotientGroup D)} (h : N' ≤ N) {x y : Option (Fin D.r) × D.E}
    (hxy : definesSamePlace (sdGen D) (N'.comap (QuotientGroup.mk' (sdJ D))) x y) :
    definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x y := by
  obtain ⟨h1, a, ha, z, hz, e⟩ := hxy
  exact ⟨h1, a, h ha, z, hz, e⟩

variable (N : Subgroup (DatumQuotientGroup D)) [N.Normal]

theorem definesSamePlace_comap_symm {x y : Option (Fin D.r) × D.E}
    (h : definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x y) :
    definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) y x := (st D N).iseqv.symm h

theorem definesSamePlace_trans {x y w : Option (Fin D.r) × D.E}
    (h : definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x y)
    (h' : definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) y w) :
    definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x w := (st D N).iseqv.trans h h'

open Classical in
theorem ind_sum (hN : IsOpen (N : Set (DatumQuotientGroup D))) {n : ℕ} (x : Option (Fin D.r) × D.E) :
    ∑ y ∈ PlaceRepresentativeSystem D N hN,
      (if definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x y then (1 : ZMod n) else 0)
      = 1 := by
  rw [Finset.sum_boole]
  obtain ⟨y0, hy0, h0⟩ := (sdReps_placeRepresentatives D N hN).1 x
  have hf : (PlaceRepresentativeSystem D N hN).filter
      (fun y => definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x y) = {y0} := by
    ext y
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, hxy⟩
      exact ((sdReps_placeRepresentatives D N hN).2 y0 hy0 y hy (definesSamePlace_trans D N h0 hxy)).symm
    · rintro rfl; exact ⟨hy0, definesSamePlace_comap_symm D N h0⟩
  rw [hf, Finset.card_singleton, Nat.cast_one]

theorem val_div {n : ℕ} (ψ₁ ψ₂ : N →* Multiplicative (ZMod n)) (x : Option (Fin D.r) × D.E) :
    val D N (ψ₁ / ψ₂) x = val D N ψ₁ x - val D N ψ₂ x := by
  unfold val sdEval
  split_ifs with h
  · rw [MonoidHom.div_apply, toAdd_div]
  · rw [sub_zero]

end PlaceRepresentativeSums
end G
end PadicSections

end

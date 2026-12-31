import ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.Shear
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.TwistAtCharacter
namespace ArtinSoluble.R.Divides
open IsLocalRing Iwasawa
variable {A O O' G G' T T' : Type} [CommRing A] [CommRing O] [CommRing O'] [CommGroup G] [TopologicalSpace G]
  [CommGroup G'] [TopologicalSpace G'] [CommGroup T] [TopologicalSpace T] [CommGroup T'] [TopologicalSpace T']
  {p : ℕ} [IsFiniteZpModule p G] [IsFiniteZpModule p G'] [IsFiniteZpModule p T] [IsFiniteZpModule p T'] [PComplete p A]
  (γ : G' →ₜ* T) (π : G' →ₜ* G) (U : OpenSubgroup G) (e : Iwasawa A T →+* O)

noncomputable def tw : Iwasawa A G' →+* Level O U :=
  (proj U).toRingHom.comp ((mapCoeff G e).comp ((push _ π).toRingHom.comp (shear A γ).toRingHom))

variable (O) in
noncomputable def levelChar : G →* (Level O U)ˣ := ((proj U).toMonoidHom.comp (of O)).toHomUnits

theorem coe_levelChar (g : G) : (levelChar O U g : Level O U) = .single (g : G ⧸ U.toSubgroup) 1 := proj_of U g

theorem levelChar_eq_one {g : G} (h : g ∈ U) : levelChar O U g = 1 :=
  Units.ext (by rw [coe_levelChar, (QuotientGroup.eq_one_iff g).2 h]; rfl)

variable [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]

end ArtinSoluble.R.Divides

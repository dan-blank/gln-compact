import ArtinConjecture.GaloisFields.GaloisRepresentations.LayerMultiplicities.RestrictedCharacters
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.layerMult
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par DworkFamily.St
open LocalCorrespondence (lf)

theorem relativeDecompositionGroup_comp_le (hS : LocalCorrespondence.LocalDataNonempty) (E : Fld) {K K' : Fld} [NumberField K] [NumberField K'] {v : RamanujanSelberg.Pl K} {w : RamanujanSelberg.Pl K'}
    (e : LocalCorrespondence.Ext (lf v) (lf w)) (i : Qb →+* (lf v).Kb) (L : Fld) :
    RelativeDecompositionGroup E (e.b.toRingHom.comp i) L ≤ RelativeDecompositionGroup E i L := by
  refine sup_le_sup_right (Subgroup.closure_mono fun g hg => ?_) _
  obtain ⟨hgE, t, ht⟩ := hg
  obtain ⟨t', ht'⟩ := (hS.2.1 _ _ e t).exists
  exact ⟨hgE, t', img_down e i t t' ht' g ht⟩

end ArtinGaloisProofs.layerMult

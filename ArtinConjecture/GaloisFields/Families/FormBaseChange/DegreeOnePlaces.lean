import Mathlib
import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
import ArtinConjecture.GaloisFields.Families.SolubleDescent.DegreeOnePlaces
import ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.PlacesAboveP
import ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise WithZeroTopology
noncomputable section
namespace ArtinGaloisProofs.F8f_blk
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)
open ArtinGalois.Fam
open LocalCorrespondence (lf)
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_sup gal_le)

theorem deg1 {A A' : Fld} [NumberField A] [NumberField A'] (h : A ≤ A') {w : RamanujanSelberg.Pl A'} {v : RamanujanSelberg.Pl A}
    (P : Ideal Zb) [P.IsMaximal] (hw : P.under (𝓞 A') = w.asIdeal) (hv : P.under (𝓞 A) = v.asIdeal)
    (hD : DecompositionGroupAt P ⊓ Gal A ≤ Gal A') (e : LocalCorrespondence.Ext (lf v) (lf w)) (he : EOv h e) :
    e.deg = 1 ∧ (lf w).q = (lf v).q ∧ ∀ y, Valued.v (e.f y) = Valued.v y := by
  obtain ⟨hq, -, hv1⟩ := ArtinGaloisProofs.F13_zero.deg_one h P hw hv hD
  refine ⟨?_, hq, hv1 e he⟩
  letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A A' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hu : w.under (𝓞 A) = v := HeightOneSpectrum.ext (by
    show w.asIdeal.under (𝓞 A) = v.asIdeal
    rw [← hw, Ideal.under_under, hv])
  subst hu
  have hd := (CharactersWithLocalConditions.dict A A' P).2.2 (by rw [CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal, CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal]; exact hD)
  rw [hw] at hd
  rw [(ArtinGaloisProofs.e_deg.deg_eq w e he).1, hd.1, hd.2]

end ArtinGaloisProofs.F8f_blk

import ArtinConjecture.GaloisFields.AutomorphicForms.ScalarProducts.Adjointness
import ForMathlib.Compatibility.MemLp
import ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_s1
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate ArtinGaloisProofs.AutomorphicInductionCharacters

section nil
open DworkFamily.St

theorem nil_layer {k' L M : Fld} [NumberField M] [NumberField L] (hM : ArtinGalois.FieldTowers.ALayer k' L M)
    (hG : letI := ArtinGalois.alg hM.2.1; IsGalois M L) : letI := ArtinGalois.alg hM.2.1; Group.IsNilpotent (L ≃ₐ[M] L) := by
  let _ := ArtinGalois.alg hM.2.1
  have := hG
  obtain ⟨m, hm⟩ := hM.2.2
  have : IsScalarTower M L Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Normal M Qb := Normal.tower_top_of_normal ℚ M Qb
  let f : ↥(DworkFamily.St.Gal M) →* (L ≃ₐ[M] L) :=
    (AlgEquiv.restrictNormalHom L).comp (IntermediateField.fixingSubgroupEquiv M).toMonoidHom
  have hf : Function.Surjective f :=
    (AlgEquiv.restrictNormalHom_surjective Qb).comp (IntermediateField.fixingSubgroupEquiv M).surjective
  refine Subgroup.nilpotent_iff_lowerCentralSeries.2 ⟨m, ?_⟩
  rw [← Subgroup.map_top_of_surjective f hf, ← Subgroup.map_lowerCentralSeries, eq_bot_iff]
  rintro _ ⟨s, hs, rfl⟩
  have h1 : (s : AbsGaloisRat) ∈ DworkFamily.St.Gal L := hm (Subgroup.top_subtype_lowerCentralSeries (DworkFamily.St.Gal M) m ▸ ⟨s, hs, rfl⟩)
  rw [Subgroup.mem_bot]
  refine AlgEquiv.ext fun x => ?_
  refine (algebraMap L Qb).injective ?_
  show algebraMap L Qb (AlgEquiv.restrictNormal (IntermediateField.fixingSubgroupEquiv M s) L x) = algebraMap L Qb x
  rw [AlgEquiv.restrictNormal_commutes]
  exact h1 ⟨_, x.2⟩

end nil

end ArtinGaloisProofs.e_s1

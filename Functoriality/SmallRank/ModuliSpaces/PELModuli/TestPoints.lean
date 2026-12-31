import Functoriality.SmallRank.ModuliSpaces.PELModuli.NoetherianSpectrum
import Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
import Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.AdmissibleGeometricPoints
import Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
import Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.MarkingsBaseChange
import Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs02
import Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
import Functoriality.SmallRank.ModuliSpaces.PELModuli.ShimuraVarietyExistence
import Functoriality.SmallRank.ModuliSpaces.PELModuli.LieAlgebraStatements
import Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.HomomorphismDescent
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (spm)
namespace ModuliTestPoints
open _root_.UnitaryShimuraModels.ShimuraModelAssembly
open ShimuraModelExistence
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {K K' : Type} [Field K] [Field K']
  [Algebra K K'] {s₀ : 𝓞 k →+* K} (S : Sh i s₀)

theorem isReduced_pullback_field_extension₂ [CharZero K] : IsReduced (pullback S.c (pullback.fst S.π (spm (algebraMap K K')))) := by
  have := S.red
  have := S.cl
  have := locallyOfFiniteType_of_qProj S.π S.qp
  have hl : LocallyOfFiniteType S.f := inferInstance
  have g := geometricallyReduced_of_isReduced_of_charZero K S.f
  have h := (geometricallyReduced_iff _).1 g
  have h1 : IsReduced (pullback S.f (spm (algebraMap K K'))) := pullback_of_geometrically h K' _
  exact isReduced_of_isOpenImmersion (isPullback_model_localization S K').isoPullback.hom

def fldSh [CharZero K] : Sh i ((algebraMap K K').comp s₀) where
  toMod := locMod S K' qProjBC
  X := pullback S.c (pullback.fst S.π (spm (algebraMap K K')))
  c := pullback.snd _ _
  cl := MorphismProperty.of_isPullback (P := @IsClosedImmersion) (IsPullback.of_hasPullback _ _) S.cl
  flat := MorphismProperty.of_isPullback (P := @Flat) (isPullback_model_localization S K') S.flat
  red := isReduced_pullback_field_extension₂ S
  adm := fun {Ω} _ _ _ s u hs => by
    refine Iff.trans ?_ (S.adm (s.comp (algebraMap K K')) u (hs.comp (algebraMap K K').injective))
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x ≫ pullback.fst _ _, ?_⟩
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact (congrArg (· ≫ pullback.fst S.π (spm (algebraMap K K'))) hx).trans (locMod_pt_fst S K' qProjBC s u)
    · rintro ⟨x, hx⟩
      exact ⟨pullback.lift x ((locMod S K' qProjBC).pt s u) (by rw [hx]; exact (locMod_pt_fst S K' qProjBC s u).symm),
        pullback.lift_snd _ _ _⟩
  opn := by
    obtain ⟨U, hU⟩ := S.opn
    refine ⟨(pullback.fst S.π (spm (algebraMap K K'))) ⁻¹ᵁ U, fun x hx => ?_⟩
    have hgen : (S.π.base ((pullback.fst S.π (spm (algebraMap K K'))).base x)).asIdeal = ⊥ := by
      have h1 : S.π.base ((pullback.fst S.π (spm (algebraMap K K'))).base x) =
          (spm (algebraMap K K')).base ((pullback.snd S.π (spm (algebraMap K K'))).base x) := pt_cond _ _ x
      rw [h1]
      change Ideal.comap (algebraMap K K') _ = ⊥
      change ((pullback.snd S.π (spm (algebraMap K K'))).base x).asIdeal = ⊥ at hx
      rw [hx]; exact Ideal.comap_bot_of_injective _ (algebraMap K K').injective
    change (pullback.fst S.π (spm (algebraMap K K'))).base x ∈ U ↔ _
    rw [hU _ hgen]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := S.c) y x hy
      exact ⟨z, hz⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(pullback.fst S.c (pullback.fst S.π (spm (algebraMap K K')))).base z, pt_cond _ _ z⟩

end ModuliTestPoints

theorem shField_holds : ShField := by
  intro k _ _ D i K K' _ _ _ σ s₀ S hs
  letI : Algebra K K' := σ.toAlgebra
  have := S.cl
  have := ShimuraModelExistence.locallyOfFiniteType_of_qProj S.π S.qp
  have hl : LocallyOfFiniteType S.f := inferInstance
  refine ⟨ModuliTestPoints.fldSh S, pullback.fst _ _, pullback.fst _ _, ShimuraModelExistence.isPullback_model_localization S K', pullback.condition,
    fun T _ s u => ShimuraModelExistence.locMod_pt_fst S K' ShimuraModelExistence.qProjBC s u, fun n h => ?_⟩
  exact ShimuraModelAssembly.comp_dim σ S.f _ _ (ShimuraModelExistence.isPullback_model_localization S K') n h
end SG

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
noncomputable section
namespace SG.ModuliTestPoints
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.ShimuraModelAssembly
export _root_.UnitaryShimuraModels.ShimuraModelAssembly (bcQ app_pointBaseChange pointBaseChange_eq_of_comp pointBaseChange_injective exists_torsion_pointBaseChange_eq pointBaseChange_comp₂ oLinear_baseChange)
open AbS Cl Lvc Polarisation
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsAlgClosed Ω] [CharZero Ω] [IsAlgClosed Ω'] [CharZero Ω']
  {s : 𝓞 k →+* Ω} {σ : Ω →+* Ω'}

end SG.ModuliTestPoints

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
open scoped TensorProduct
noncomputable section
namespace SG.ModuliTestPoints
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.ShimuraModelAssembly
export _root_.UnitaryShimuraModels.ShimuraModelAssembly (isDifferential_comp₅ isIso_baseChange lIso_iff_cl_eq oLinear_baseChange specMap_algebraMap_comm)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {s : 𝓞 k →+* Ω} {σ : Ω →+* Ω'}

end SG.ModuliTestPoints

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
open scoped TensorProduct
noncomputable section
namespace SG.ModuliTestPoints
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.ShimuraModelAssembly
export _root_.UnitaryShimuraModels.ShimuraModelAssembly (app_pointBaseChange)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsAlgClosed Ω] [CharZero Ω] [IsAlgClosed Ω'] [CharZero Ω']
  {s : 𝓞 k →+* Ω} {σ : Ω →+* Ω'}

end SG.ModuliTestPoints

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS HomBaseChange ClRigid LieAlgebraBaseChange ExistsUniqueLieDifferential Rigid)
namespace ModuliTestPoints
open _root_.UnitaryShimuraModels.ShimuraModelAssembly
export _root_.UnitaryShimuraModels.ShimuraModelAssembly (app_pointBaseChange pointBaseChange_injective epi_g hom_desc isBaseChange_comp_iso lIso_iff_cl_eq)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsAlgClosed Ω] [CharZero Ω] [IsAlgClosed Ω'] [CharZero Ω']
  {s : 𝓞 k →+* Ω} {σ : Ω →+* Ω'}

end ModuliTestPoints

end SG

end
end
end MiddleDegreeVanishing
end
end

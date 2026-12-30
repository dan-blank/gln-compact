import AbelianVarieties.ThetaFunctions.Assembly.Homomorphisms
import AbelianVarieties.ThetaFunctions.ThetaModels.ComplexLinear
import AbelianVarieties.ThetaFunctions.GeometricPoints.StructureMorphism

namespace ThetaGeometricPoints.MorphismStabilizer

open Five CategoryTheory AlgebraicGeometry Limits
open scoped TensorProduct
variable {K : Fld} {A B : AbVar K}

theorem spec_fix (g : Gal K) :
    specMap (g.1 : Qb →+* Qb) ≫ specMap (algebraMap K Qb) = specMap (algebraMap K Qb) := by
  rw [StructureMorphism.specMap_comp, fix_comp]

noncomputable def hat (A : AbVar K) (g : Gal K) :
    pullback A.X.hom (specMap (algebraMap K Qb)) ⟶ pullback A.X.hom (specMap (algebraMap K Qb)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ specMap (g.1 : Qb →+* Qb)) (by
    rw [Category.assoc, spec_fix, pullback.condition])

noncomputable def sec (P : Geo A) :
    Spec (.of Qb) ⟶ pullback A.X.hom (specMap (algebraMap K Qb)) :=
  pullback.lift P.mor (𝟙 _) ((StructureMorphism.mor_comp P).trans (Category.id_comp _).symm)

theorem sec_hat (g : Gal K) (P : Geo A) :
    sec (g • P) ≫ hat A g = specMap (g.1 : Qb →+* Qb) ≫ sec P := by
  apply pullback.hom_ext
  · simp only [hat, sec, Category.assoc, pullback.lift_fst]
    rfl
  · simp only [hat, sec, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
      Category.id_comp, Category.comp_id]

theorem isAlg_conj {φ : Geo A →+ Geo B} (h : IsAlg φ) (g : Gal K) :
    IsAlg ((DistribSMul.toAddMonoidHom (Geo B) g).comp
      (φ.comp (DistribSMul.toAddMonoidHom (Geo A) g⁻¹))) := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨hat A g ≫ f, ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf, hat, pullback.lift_snd_assoc, Category.assoc, spec_fix]
  · obtain rfl : s = sec (g • g⁻¹ • P) := pullback.hom_ext
      (by rw [h₁, smul_inv_smul, sec, pullback.lift_fst]) (by rw [h₂, sec, pullback.lift_snd])
    rw [← Category.assoc, sec_hat, Category.assoc,
      ← h _ (sec (g⁻¹ • P)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)]
    rfl

end ThetaGeometricPoints.MorphismStabilizer

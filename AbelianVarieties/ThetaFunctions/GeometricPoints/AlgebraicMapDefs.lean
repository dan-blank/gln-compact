import AbelianVarieties.ThetaFunctions.Assembly.Lemmas
import AbelianVarieties.ThetaFunctions.GeometricPoints.Defs
import AbelianVarieties.ThetaFunctions.Reduction.AbelianVarietyDefs

namespace ThetaGeometricPoints

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Five

variable {K F : Fld}

def IsAlg {A : AbVar K} {B : AbVar F} (φ : Geo A →+ Geo B) : Prop :=
  ∃ f : pullback A.X.hom (specMap (algebraMap K Qb)) ⟶ B.X.left,
    f ≫ B.X.hom = pullback.snd _ _ ≫ specMap (algebraMap F Qb) ∧
    ∀ (P : Geo A) (s : Spec (.of Qb) ⟶ pullback A.X.hom (specMap (algebraMap K Qb))),
      s ≫ pullback.fst _ _ = P.mor → s ≫ pullback.snd _ _ = 𝟙 _ → (φ P).mor = s ≫ f

attribute [instance] Emb.prime

variable [NumberField K]
end ThetaGeometricPoints

import Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.SystemDefs
import Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.QuasiProjective
import Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.WeilBound
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CharactersWithLocalConditions AutomorphyLiftingStatement
open GoodReductionJacobian.RelativeGroupLaw
open scoped MonObj TensorProduct
noncomputable section
namespace AbelianSurfaceModularity.RelativeGroupLawSpecialization
open SystemToSurfaceStatement (toQ)
abbrev ob (R : Type) [CommRing R] [Algebra ℚ R] : Over (Spec (.of ℚ)) := Over.mk (AV.sp ℚ R)
variable {R S T : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] [CommRing T] [Algebra ℚ T]
  {A V W : Over (Spec (.of ℚ))}
def mp (a : R →+* S) : ob S ⟶ ob R := Over.homMk (Spec.map (CommRingCat.ofHom a)) (Subsingleton.elim _ _)
abbrev TT (A : Over (Spec (.of ℚ))) (R : Type) [CommRing R] [Algebra ℚ R] : Over (Spec (.of ℚ)) :=
  Over.mk (pullback.fst A.hom (AV.sp ℚ R) ≫ A.hom)
def pr : TT A R ⟶ A := Over.homMk (pullback.fst _ _) rfl
def qq : TT A R ⟶ ob R := Over.homMk (pullback.snd _ _) (Subsingleton.elim _ _)
def lf (X : V ⟶ A) (k : V ⟶ ob R) : V ⟶ TT A R :=
  Over.homMk (pullback.lift X.left k.left (Subsingleton.elim _ _)) (Subsingleton.elim _ _)
@[reassoc] theorem familyLift_comp_proj (X : V ⟶ A) (k : V ⟶ ob R) : lf X k ≫ pr = X := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
@[reassoc] theorem lf_comp_qq (X : V ⟶ A) (k : V ⟶ ob R) : lf X k ≫ qq = k := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
theorem tt_ext {y z : V ⟶ TT A R} (h1 : y ≫ pr = z ≫ pr) (h2 : y ≫ qq = z ≫ qq) : y = z :=
  Over.OverMorphism.ext (pullback.hom_ext (congrArg Over.Hom.left h1) (congrArg Over.Hom.left h2))
@[reassoc] theorem comp_familyLift (h : W ⟶ V) (X : V ⟶ A) (k : V ⟶ ob R) : h ≫ lf X k = lf (h ≫ X) (h ≫ k) :=
  tt_ext (by rw [Category.assoc, familyLift_comp_proj, familyLift_comp_proj]) (by rw [Category.assoc, lf_comp_qq, lf_comp_qq])
def bc (a : R →+* S) : TT A S ⟶ TT A R := lf pr (qq ≫ mp a)
@[reassoc] theorem lf_comp_bc (a : R →+* S) (X : V ⟶ A) (k : V ⟶ ob S) : lf X k ≫ bc a = lf X (k ≫ mp a) := by
  rw [bc, comp_familyLift, familyLift_comp_proj, lf_comp_qq_assoc]
def mk (v : TT A R ⟶ A) : SchemeHomOver (pullback.snd A.hom (AV.sp ℚ R)) (pullback.snd A.hom (AV.sp ℚ R)) :=
  ⟨(lf v qq).left, pullback.lift_snd _ _ _⟩
theorem mk_fst (v : TT A R ⟶ A) : (mk v).1 ≫ pullback.fst _ _ = v.left := pullback.lift_fst _ _ _
theorem mk_sec (v : TT A R ⟶ A) (y : Spec (.of R) ⟶ pullback A.hom (AV.sp ℚ R)) (hy : y ≫ pullback.snd _ _ = 𝟙 _)
    (X : ob R ⟶ A) (hX : y ≫ pullback.fst _ _ = X.left) :
    y ≫ (mk v).1 ≫ pullback.fst _ _ = (lf X (𝟙 _) ≫ v).left := by
  rw [mk_fst, show y = (lf X (𝟙 _)).left from pullback.hom_ext (hX.trans (pullback.lift_fst _ _ _).symm)
    (hy.trans (pullback.lift_snd _ _ _).symm)]
  rfl

end AbelianSurfaceModularity.RelativeGroupLawSpecialization

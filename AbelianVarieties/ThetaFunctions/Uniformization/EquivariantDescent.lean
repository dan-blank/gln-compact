import AbelianVarieties.ThetaFunctions.Assembly.Lemmas
import AbelianVarieties.ThetaFunctions.GeometricPoints.AlgebraicMapDefs
import AbelianVarieties.ThetaFunctions.GeometricPoints.BaseChangeMorphism
import AbelianVarieties.ThetaFunctions.Parts.Part01
import AbelianVarieties.ThetaFunctions.Galois.Baire
import AbelianVarieties.ThetaFunctions.GeometricPoints.FixedField
import AbelianVarieties.ThetaFunctions.Uniformization.Defs
import AbelianVarieties.ThetaFunctions.FieldEmbeddings.FixedElements

open Five ThetaGeometricPoints TorusPolarisation.T AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K F M M' : Fld} {A : AbVar K} {B : AbVar F} {e : Qb →+* ℂ} {ε : ℚ → Qb} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ Cx A e}
  {j' : V (Fin g') →+ Cx B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A} {π' : RationalVectorPair (Fin g') →+ ThetaGeometricPoints.Geo B}
section
open Limits GeometricBaseChange MonObj

def cst {T : Scheme.{0}} (t : T ⟶ Spec (.of Qb)) (P : ThetaGeometricPoints.Geo A) :
    Over.mk (t ≫ specMap (algebraMap K Qb)) ⟶ A.X :=
  (Over.homMk t rfl : _ ⟶ spec (algebraMap K Qb)) ≫ P.hom

theorem d_add {T : Scheme.{0}} {t : T ⟶ Spec (.of Qb)} {R : Type} [CommRing R] {c : Qb →+* R}
    {s : Spec (.of R) ⟶ T} (hs : s ≫ t = specMap c) {a} (ha : c.comp (algebraMap K Qb) = a)
    (x : Over.mk (t ≫ specMap (algebraMap K Qb)) ⟶ A.X) {Q : AdditiveValuedPoints A a} (h : s ≫ x.left = Q.mor)
    (P : ThetaGeometricPoints.Geo A) : s ≫ (x * cst t P).left = (Q + AdditiveValuedPoints.map A c ha P).mor := by
  have := MonObj.comp_mul (ovr t ha s hs) x (cst t P)
  rw [show ovr t ha s hs ≫ x = Q.hom from Over.OverMorphism.ext h,
    show ovr t ha s hs ≫ cst t P = (AdditiveValuedPoints.map A c ha P).hom from Over.OverMorphism.ext
      ((Category.assoc s t P.mor).symm.trans (congrArg (· ≫ P.mor) hs))] at this
  exact congrArg CommaMorphism.left this

def trl (P : ThetaGeometricPoints.Geo A) : bar A ⟶ bar A :=
  pullback.lift ((Over.homMk (pullback.fst _ _) pullback.condition * cst (pullback.snd _ _) P :
    Over.mk (_ ≫ _) ⟶ A.X).left) (pullback.snd _ _) (Over.w _)

@[reassoc] theorem translationByPoint_comp_snd (P : ThetaGeometricPoints.Geo A) : trl P ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

@[reassoc] theorem sec_trl {R : Type} [CommRing R] {c : Qb →+* R} {a}
    (ha : c.comp (algebraMap K Qb) = a) (Q : AdditiveValuedPoints A a) (P : ThetaGeometricPoints.Geo A) :
    sec c ha Q ≫ trl P = sec c ha (Q + AdditiveValuedPoints.map A c ha P) := pullback.hom_ext
  (by rw [Category.assoc, trl, pullback.lift_fst, sec_fst]
      exact d_add (sec_snd _ _ _) ha _ (sec_fst _ _ _) P)
  (by rw [Category.assoc, translationByPoint_comp_snd, sec_snd, sec_snd])

theorem translationByPoint_comp_eq_id {P Q : ThetaGeometricPoints.Geo A} (h : P + Q = 0) : trl P ≫ trl Q = 𝟙 _ := pullback.hom_ext
  (alg_ext (by simp only [Category.assoc, pullback.condition, translationByPoint_comp_snd_assoc, Category.id_comp])
    fun R => by
      rw [Category.assoc, sec_trl_assoc, sec_trl_assoc, add_assoc, ← map_add, h, map_zero, add_zero,
        Category.id_comp])
  (by rw [Category.assoc, translationByPoint_comp_snd, translationByPoint_comp_snd, Category.id_comp])

instance (P : ThetaGeometricPoints.Geo A) : IsIso (trl P) :=
  ⟨trl (-P), translationByPoint_comp_eq_id (add_neg_cancel P), translationByPoint_comp_eq_id (neg_add_cancel P)⟩

end

end ThetaUniformization.UniformizationLemmas

end

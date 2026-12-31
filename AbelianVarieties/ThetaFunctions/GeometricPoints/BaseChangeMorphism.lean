import AbelianVarieties.ThetaFunctions.Assembly.Lemmas
import AbelianVarieties.ThetaFunctions.GeometricPoints.AlgebraicMapDefs
import AbelianVarieties.ThetaFunctions.GeometricPoints.BaseChange
import AbelianVarieties.ThetaFunctions.GeometricPoints.StructureMorphism

namespace ThetaGeometricPoints.GeometricBaseChange

open Five CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : Fld} {A : AbVar K} {B : AbVar F}

theorem ext_of_sections {W Y S : Scheme.{0}} (t : W ⟶ Spec (.of Qb)) [LocallyOfFiniteType t]
    [IsReduced W] (i : Y ⟶ S) [IsSeparated i] {f g : W ⟶ Y} (h : f ≫ i = g ≫ i)
    (H : ∀ s : Spec (.of Qb) ⟶ W, s ≫ t = 𝟙 _ → s ≫ f = s ≫ g) : f = g := by
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace t
  refine ext_of_fromSpecResidueField_eq f g i (closedPoints W) ?_ (fun x hx => ?_) h
  · rw [dense_iff_closure_eq, closure_closedPoints]
  · rw [← cancel_epi (Spec.map (residueFieldIsoBase t x hx).hom), ← Category.assoc,
      ← Category.assoc]
    exact H (pointOfClosedPoint t x hx) (pointOfClosedPoint_comp t x hx)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

noncomputable def mkPt (m : Spec (.of Ω) ⟶ A.X.left) (h : m ≫ A.X.hom = specMap a) : AdditiveValuedPoints A a :=
  ofHom (Over.homMk m h)

theorem alg_ext {f g : bar A ⟶ B.X.left} (h : f ≫ B.X.hom = g ≫ B.X.hom)
    (H : ∀ P : Geo A, sec (RingHom.id Qb) (id_comp_algebraMap K) P ≫ f = sec (RingHom.id Qb) (id_comp_algebraMap K) P ≫ g) : f = g := by
  refine ext_of_sections (pullback.snd _ _) B.X.hom h fun s hs => ?_
  have e : s = sec (RingHom.id Qb) (id_comp_algebraMap K) (mkPt (s ≫ pullback.fst _ _)
      (by rw [Category.assoc, pullback.condition, reassoc_of% hs])) :=
    pullback.hom_ext (by rw [sec_fst]; rfl) (by rw [sec_snd, specMap_id, hs])
  rw [e]
  exact H _

variable {φ φ' : Geo A →+ Geo B}

noncomputable def mor (h : IsAlg φ) : bar A ⟶ B.X.left := h.choose

@[reassoc] theorem mor_hom (h : IsAlg φ) :
    mor h ≫ B.X.hom = pullback.snd _ _ ≫ specMap (algebraMap F Qb) := h.choose_spec.1

end ThetaGeometricPoints.GeometricBaseChange

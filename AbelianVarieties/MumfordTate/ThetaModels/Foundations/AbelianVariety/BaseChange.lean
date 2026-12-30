import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.ExtremalEpi
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.AbelianVariety.PointHom

section
open Abc.Galois
namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : AlgNumberField} {A : Variety K} {B : Variety F}

noncomputable abbrev geometricFibre (A : Variety K) : Scheme.{0} :=
  pullback A.X.hom (specMorphism (algebraMap K AlgNumbers))

instance : IsIntegral (geometricFibre A) :=
  GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

def pointOfHom (x : specOverBase a ⟶ A.X) : ValuedPoint A a := Additive.ofMul x

theorem id_comp_algebraMap_algNumbers (K : AlgNumberField) :
    (RingHom.id AlgNumbers).comp (algebraMap K AlgNumbers) = algebraMap K AlgNumbers := rfl

noncomputable def liftPoint (e : AlgNumbers →+* Ω) (ha : e.comp (algebraMap K AlgNumbers) = a)
    (P : ValuedPoint A a) :
    Spec (.of Ω) ⟶ geometricFibre A :=
  pullback.lift P.toSchemeHom (specMorphism e) (by
    rw [toSchemeHom_comp_structure, specMap_comp_specMap, ha])

@[reassoc] theorem liftPoint_fst (e : AlgNumbers →+* Ω) (ha : e.comp (algebraMap K AlgNumbers) = a)
    (P : ValuedPoint A a) :
    liftPoint e ha P ≫ pullback.fst _ _ = P.toSchemeHom := pullback.lift_fst _ _ _

@[reassoc] theorem liftPoint_snd (e : AlgNumbers →+* Ω) (ha : e.comp (algebraMap K AlgNumbers) = a)
    (P : ValuedPoint A a) :
    liftPoint e ha P ≫ pullback.snd _ _ = specMorphism e := pullback.lift_snd _ _ _

theorem specMap_ringHom_id (R : Type) [CommRing R] : specMorphism (RingHom.id R) = 𝟙 _ := by
  simp [specMorphism]

variable {φ φ' : GeometricPoint A →+ GeometricPoint B}
section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of AlgNumbers))

noncomputable def homOverBase {e : AlgNumbers →+* Ω} (ha : e.comp (algebraMap K AlgNumbers) = a)
    (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = specMorphism e) :
    specOverBase a ⟶ Over.mk (t ≫ specMorphism (algebraMap K AlgNumbers)) :=
  Over.homMk s (by
    change s ≫ t ≫ _ = specMorphism a
    rw [reassoc_of% hs, specMap_comp_specMap, ha])

end Add

end Abc.AbelianVariety

end

section
open Abc.Galois
namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : AlgNumberField} {A : Variety K} {B : Variety F}

theorem hom_ext_of_sections {W Y S : Scheme.{0}} (t : W ⟶ Spec (.of AlgNumbers))
    [LocallyOfFiniteType t]
    [IsReduced W] (i : Y ⟶ S) [IsSeparated i] {f g : W ⟶ Y} (h : f ≫ i = g ≫ i)
    (H : ∀ s : Spec (.of AlgNumbers) ⟶ W, s ≫ t = 𝟙 _ → s ≫ f = s ≫ g) : f = g := by
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace t
  refine ext_of_fromSpecResidueField_eq f g i (closedPoints W) ?_ (fun x hx => ?_) h
  · rw [dense_iff_closure_eq, closure_closedPoints]
  · rw [← cancel_epi (Spec.map (residueFieldIsoBase t x hx).hom), ← Category.assoc,
      ← Category.assoc]
    exact H (pointOfClosedPoint t x hx) (pointOfClosedPoint_comp t x hx)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

noncomputable def pointOfSchemeHom (m : Spec (.of Ω) ⟶ A.X.left)
    (h : m ≫ A.X.hom = specMorphism a) : ValuedPoint A a :=
  pointOfHom (Over.homMk m h)

theorem geometricFibre_hom_ext {f g : geometricFibre A ⟶ B.X.left} (h : f ≫ B.X.hom = g ≫ B.X.hom)
    (H : ∀ P : GeometricPoint A,
      liftPoint (RingHom.id AlgNumbers) (id_comp_algebraMap_algNumbers K) P ≫ f = liftPoint
      (RingHom.id AlgNumbers) (id_comp_algebraMap_algNumbers K) P ≫ g) : f = g := by
  refine hom_ext_of_sections (pullback.snd _ _) B.X.hom h fun s hs => ?_
  have e : s = liftPoint (RingHom.id AlgNumbers) (id_comp_algebraMap_algNumbers K)
    (pointOfSchemeHom (s ≫ pullback.fst _ _)
      (by rw [Category.assoc, pullback.condition, reassoc_of% hs])) :=
    pullback.hom_ext (by rw [liftPoint_fst]; rfl) (by rw [liftPoint_snd, specMap_ringHom_id, hs])
  rw [e]
  exact H _

variable {φ φ' : GeometricPoint A →+ GeometricPoint B}

noncomputable def underlyingHom (h : IsGeometricHom φ) : geometricFibre A ⟶ B.X.left := h.choose

@[reassoc] theorem underlyingHom_comp_structure (h : IsGeometricHom φ) :
    underlyingHom h ≫ B.X.hom = pullback.snd _ _ ≫ specMorphism (algebraMap F AlgNumbers) :=
      h.choose_spec.1

end Abc.AbelianVariety

end

section
open Abc.Galois
namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
section
variable {K : AlgNumberField}

theorem isReduced_tensor_algNumbers (L : Type) [Field L] [Algebra K L] :
    IsReduced (TensorProduct K L AlgNumbers) := by
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB => ?_
  have := (Subalgebra.fg_iff_finiteType B).1 hB
  let _ : Field B := (Subalgebra.isField_of_algebraic B).toField
  have : Algebra.IsAlgebraic K B := .of_injective B.val Subtype.val_injective
  have : Algebra.FormallyUnramified K B := .of_isSeparable K B
  exact Algebra.FormallyUnramified.isReduced_of_field L _

instance : GeometricallyReduced (specMorphism (algebraMap K AlgNumbers)) := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun L _ _ => ?_⟩
  have := isReduced_tensor_algNumbers (K := K) L
  exact isReduced_of_isOpenImmersion (pullbackSymmetry _ _ ≪≫ pullbackSpecIso K L AlgNumbers).hom

instance : Flat (specMorphism (algebraMap K AlgNumbers)) := inferInstance

instance : Surjective (specMorphism (algebraMap K AlgNumbers)) := inferInstance

variable {A B : Variety K} {φ : GeometricPoint A →+ GeometricPoint B}

end

end Abc.AbelianVariety

end

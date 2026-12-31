import Mathlib
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.BijectiveBaseChange
section
namespace FermatProofs.S_AlgebraicGeometry_isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

noncomputable section

namespace GlobalSectionsBaseChange

variable {k : Type u} [CommRing k] {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of k))
  (A : Type u) [CommRing A] [Algebra k A]

abbrev bc : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k A))

open FermatProofs.S_AlgebraicGeometry_bijective_appTop_pullback_snd_of_bijective_appTop.GlobalSectionsBaseChange (toSec)
abbrev toSecA (U : X.Opens) :
    CommRingCat.of A ⟶ Γ(pullback fX (bc A), (pullback.fst fX (bc A)) ⁻¹ᵁ U) :=
  toSec (pullback.snd fX (bc A)) ((pullback.fst fX (bc A)) ⁻¹ᵁ U)

open FermatProofs.S_AlgebraicGeometry_bijective_appTop_pullback_snd_of_bijective_appTop.GlobalSectionsBaseChange (appLE_congrHom appLE_top_top)
theorem toSec_app (U : X.Opens) :
    toSec fX U ≫ (pullback.fst fX (bc A)).app U =
      CommRingCat.ofHom (algebraMap k A) ≫ toSecA fX A U := by
  rw [toSec, toSecA, toSec, Category.assoc, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
    appLE_congrHom pullback.condition, ← Scheme.Hom.appLE_comp_appLE _ _ ⊤ ⊤ _ le_top,
    appLE_top_top, ← Scheme.ΓSpecIso_inv_naturality_assoc]

theorem isPushout_toSec_app {U : X.Opens} (hU : IsAffineOpen U) :
    IsPushout (CommRingCat.ofHom (algebraMap k A)) (toSec fX U) (toSecA fX A U)
      ((pullback.fst fX (bc A)).app U) := by
  set fst := pullback.fst fX (bc A) with hfst
  set snd := pullback.snd fX (bc A) with hsnd
  have : IsAffineHom fst := MorphismProperty.pullback_fst _ _ inferInstance
  have hU' : IsAffineOpen (fst ⁻¹ᵁ U) := hU.preimage fst
  have : IsAffine U := hU
  have : IsAffine (fst ⁻¹ᵁ U) := hU'

  have sq : IsPullback (fst ∣_ U) ((fst ⁻¹ᵁ U).ι ≫ snd) (U.ι ≫ fX) (bc A) :=
    (isPullback_morphismRestrict fst U).paste_vert (IsPullback.of_hasPullback fX (bc A))

  have c1 : (fst ∣_ U) ≫ hU.isoSpec.hom = hU'.isoSpec.hom ≫ Spec.map (fst.app U) := by
    have h := IsAffineOpen.SpecMap_appLE_fromSpec fst hU hU' (le_refl (fst ⁻¹ᵁ U))
    rw [Scheme.Hom.appLE_eq_app, IsAffineOpen.fromSpec, IsAffineOpen.fromSpec,
      Category.assoc, ← morphismRestrict_ι] at h
    simp only [← Category.assoc] at h
    rw [cancel_mono] at h

    rw [← cancel_mono hU.isoSpec.inv, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, h, Iso.hom_inv_id_assoc]
  have c2 : ((fst ⁻¹ᵁ U).ι ≫ snd) ≫ (Iso.refl _).hom = hU'.isoSpec.hom ≫ Spec.map (toSecA fX A U) := by
    have h := IsAffineOpen.SpecMap_appLE_fromSpec snd (isAffineOpen_top _) hU' le_top
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, IsAffineOpen.fromSpec,
      Category.assoc] at h
    rw [Iso.refl_hom, Category.comp_id, toSecA, toSec, Spec.map_comp, ← cancel_epi hU'.isoSpec.inv,
      Iso.inv_hom_id_assoc, h]
  have c3 : (U.ι ≫ fX) ≫ (Iso.refl _).hom = hU.isoSpec.hom ≫ Spec.map (toSec fX U) := by
    have h := IsAffineOpen.SpecMap_appLE_fromSpec fX (isAffineOpen_top _) hU le_top
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, IsAffineOpen.fromSpec,
      Category.assoc] at h
    rw [Iso.refl_hom, Category.comp_id, toSec, Spec.map_comp, ← cancel_epi hU.isoSpec.inv,
      Iso.inv_hom_id_assoc, h]
  have sq' : IsPullback (Spec.map (fst.app U)) (Spec.map (toSecA fX A U)) (Spec.map (toSec fX U))
      (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
    sq.of_iso hU'.isoSpec hU.isoSpec (Iso.refl _) (Iso.refl _) c1 c2 c3 (by simp)

  have sq'' : IsPullback (fst.app U).op (toSecA fX A U).op (toSec fX U).op
      (CommRingCat.ofHom (algebraMap k A)).op :=
    IsPullback.of_map Scheme.Spec (congrArg Quiver.Hom.op (toSec_app fX A U)) sq'
  exact sq''.unop

end GlobalSectionsBaseChange

namespace GlobalSectionsBaseChange

section Over

variable (k : Type u) [CommRing k]

attribute [local instance] FermatProofs.S_AlgebraicGeometry_bijective_appTop_pullback_snd_of_bijective_appTop.GlobalSectionsBaseChange.secAlgebra

variable (X : Scheme.{u}) [X.Over (Spec (CommRingCat.of k))]

attribute [local simp] FermatProofs.S_AlgebraicGeometry_bijective_appTop_pullback_snd_of_bijective_appTop.GlobalSectionsBaseChange.resAlgHom_apply

attribute [local simp] FermatProofs.S_AlgebraicGeometry_bijective_appTop_pullback_snd_of_bijective_appTop.GlobalSectionsBaseChange.res_apply

variable (A : Type u) [CommRing A] [Algebra k A]

abbrev XA : Scheme.{u} := pullback (X ↘ Spec (CommRingCat.of k)) (bc A)

abbrev fstA : XA k X A ⟶ X := pullback.fst (X ↘ Spec (CommRingCat.of k)) (bc A)

example : (XA k X A ↘ Spec (CommRingCat.of A)) = pullback.snd (X ↘ Spec (CommRingCat.of k)) (bc A) :=
  rfl

scoped instance secAlgebraK (W : (XA k X A).Opens) : Algebra k Γ(XA k X A, W) :=
  ((algebraMap A Γ(XA k X A, W)).comp (algebraMap k A)).toAlgebra

scoped instance isScalarTower_secK (W : (XA k X A).Opens) : IsScalarTower k A Γ(XA k X A, W) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

open FermatProofs.S_AlgebraicGeometry_bijective_appTop_pullback_snd_of_bijective_appTop.GlobalSectionsBaseChange (toSec)
def appAlgHom (V : X.Opens) : Γ(X, V) →ₐ[k] Γ(XA k X A, (fstA k X A) ⁻¹ᵁ V) :=
  { ((fstA k X A).app V).hom with
    commutes' := fun a => by
      change (toSec (X ↘ Spec (CommRingCat.of k)) V ≫ (fstA k X A).app V) a =
        (CommRingCat.ofHom (algebraMap k A) ≫ toSecA (X ↘ Spec (CommRingCat.of k)) A V) a
      rw [toSec_app] }

@[scoped simp] theorem appAlgHom_apply (V : X.Opens) (s : Γ(X, V)) :
    appAlgHom k X A V s = (fstA k X A).app V s := rfl

scoped instance appAlgebra (V : X.Opens) : Algebra Γ(X, V) Γ(XA k X A, (fstA k X A) ⁻¹ᵁ V) :=
  ((fstA k X A).app V).hom.toAlgebra

scoped instance isScalarTower_app (V : X.Opens) : IsScalarTower k Γ(X, V) Γ(XA k X A, (fstA k X A) ⁻¹ᵁ V) :=
  IsScalarTower.of_algebraMap_eq fun a => ((appAlgHom k X A V).commutes a).symm

def baseChangeSections (V : X.Opens) : A ⊗[k] Γ(X, V) →ₐ[A] Γ(XA k X A, (fstA k X A) ⁻¹ᵁ V) :=
  Algebra.TensorProduct.lift (Algebra.ofId A _) (appAlgHom k X A V) fun _ _ => Commute.all _ _

@[scoped simp] theorem baseChangeSections_tmul (V : X.Opens) (a : A) (s : Γ(X, V)) :
    baseChangeSections k X A V (a ⊗ₜ s) = algebraMap A _ a * (fstA k X A).app V s :=
  Algebra.TensorProduct.lift_tmul _ _ _ a s

theorem preimage_mono {U V : X.Opens} (h : V ≤ U) : (fstA k X A) ⁻¹ᵁ V ≤ (fstA k X A) ⁻¹ᵁ U :=
  fun _ hx => h hx

open FermatProofs.S_AlgebraicGeometry_bijective_appTop_pullback_snd_of_bijective_appTop.GlobalSectionsBaseChange (res)
theorem res_baseChangeSections {U V : X.Opens} (h : V ≤ U) (x : A ⊗[k] Γ(X, U)) :
    res A (XA k X A) (preimage_mono k X A h) (baseChangeSections k X A U x) =
      baseChangeSections k X A V (LinearMap.lTensor A (res k X h) x) :=
  _root_.FermatProofs.S_AlgebraicGeometry_bijective_appTop_pullback_snd_of_bijective_appTop.GlobalSectionsBaseChange.res_baseChangeSections k X A h x

theorem isPushout_sections {U : X.Opens} (hU : IsAffineOpen U) :
    Algebra.IsPushout k A Γ(X, U) Γ(XA k X A, (fstA k X A) ⁻¹ᵁ U) :=
  CommRingCat.isPushout_iff_isPushout.mp (isPushout_toSec_app (X ↘ Spec (CommRingCat.of k)) A hU)

theorem baseChangeSections_eq_equiv {U : X.Opens} (hU : IsAffineOpen U) :
    haveI := isPushout_sections k X A hU
    (baseChangeSections k X A U : A ⊗[k] Γ(X, U) → _) =
      Algebra.IsPushout.equiv k A Γ(X, U) (Γ(XA k X A, (fstA k X A) ⁻¹ᵁ U)) :=
  _root_.FermatProofs.S_AlgebraicGeometry_bijective_appTop_pullback_snd_of_bijective_appTop.GlobalSectionsBaseChange.baseChangeSections_eq_equiv k X A hU

theorem bijective_baseChangeSections {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (baseChangeSections k X A U) :=
  _root_.FermatProofs.S_AlgebraicGeometry_bijective_appTop_pullback_snd_of_bijective_appTop.GlobalSectionsBaseChange.bijective_baseChangeSections k X A hU

end Over

end GlobalSectionsBaseChange
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat.GlobalSectionsBaseChange"

namespace GlobalSectionsBaseChange
attribute [local simp] FermatProofs.S_AlgebraicGeometry_bijective_appTop_pullback_snd_of_bijective_appTop.GlobalSectionsBaseChange.resAlgHom_apply
attribute [local simp] FermatProofs.S_AlgebraicGeometry_bijective_appTop_pullback_snd_of_bijective_appTop.GlobalSectionsBaseChange.res_apply

open TopologicalSpace Opposite

p2m_reactivate "FermatProofs.S_AlgebraicGeometry_isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat.GlobalSectionsBaseChange"

section Cech

variable (k : Type u) [CommRing k] (X : Scheme.{u}) [X.Over (Spec (CommRingCat.of k))]
  (A : Type u) [CommRing A] [Algebra k A]

attribute [local instance] FermatProofs.S_AlgebraicGeometry_bijective_appTop_pullback_snd_of_bijective_appTop.GlobalSectionsBaseChange.secAlgebra
theorem injective_baseChangeSections [Module.Flat k A] {V : X.Opens} (hV : IsCompact (V : Set X)) :
    Function.Injective (baseChangeSections k X A V) :=
  _root_.FermatProofs.S_AlgebraicGeometry_bijective_appTop_pullback_snd_of_bijective_appTop.GlobalSectionsBaseChange.injective_baseChangeSections k X A hV

theorem bijective_baseChangeSections_top [CompactSpace X] [QuasiSeparatedSpace X] [Module.Flat k A] :
    Function.Bijective (baseChangeSections k X A ⊤) :=
  _root_.FermatProofs.S_AlgebraicGeometry_bijective_appTop_pullback_snd_of_bijective_appTop.GlobalSectionsBaseChange.bijective_baseChangeSections_top k X A

end Cech
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat.GlobalSectionsBaseChange"

p2m_reactivate "FermatProofs.S_AlgebraicGeometry_isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat.GlobalSectionsBaseChange"

end GlobalSectionsBaseChange
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat.GlobalSectionsBaseChange"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat.GlobalSectionsBaseChange"

open FermatProofs.S_AlgebraicGeometry_bijective_appTop_pullback_snd_of_bijective_appTop (GlobalSectionsBaseChange.isPushout_appTop)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct in
set_option synthInstance.maxHeartbeats 1600000 in
set_option maxHeartbeats 6400000 in
theorem _root_.AlgebraicGeometry.isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat
    {k : Type u} [CommRing k] {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of k))
    [CompactSpace X] [QuasiSeparatedSpace X]
    (A : Type u) [CommRing A] [Algebra k A] [Module.Flat k A] :
    IsPushout (CommRingCat.ofHom (algebraMap k A))
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appTop)
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (pullback.snd fX (Spec.map (CommRingCat.ofHom (algebraMap k A)))).appTop)
      (pullback.fst fX (Spec.map (CommRingCat.ofHom (algebraMap k A)))).appTop :=
  GlobalSectionsBaseChange.isPushout_appTop fX A
end S_AlgebraicGeometry_isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat
end FermatProofs
end

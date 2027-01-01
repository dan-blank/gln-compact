import Mathlib
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.BijectiveBaseChange
namespace FermatProofs.S_AlgebraicGeometry_isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat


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

open FermatProofs.S_AlgebraicGeometry_bijective_appTop_pullback_snd_of_bijective_appTop.GlobalSectionsBaseChange (res)
end Over

end GlobalSectionsBaseChange
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat.GlobalSectionsBaseChange"

p2m_reactivate "FermatProofs.S_AlgebraicGeometry_isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat.GlobalSectionsBaseChange"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat.GlobalSectionsBaseChange"

open FermatProofs.S_AlgebraicGeometry_bijective_appTop_pullback_snd_of_bijective_appTop (GlobalSectionsBaseChange.isPushout_appTop)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct in
theorem _root_.AlgebraicGeometry.isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat
    {k : Type u} [CommRing k] {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of k))
    [CompactSpace X] [QuasiSeparatedSpace X]
    (A : Type u) [CommRing A] [Algebra k A] [Module.Flat k A] :
    IsPushout (CommRingCat.ofHom (algebraMap k A))
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appTop)
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (pullback.snd fX (Spec.map (CommRingCat.ofHom (algebraMap k A)))).appTop)
      (pullback.fst fX (Spec.map (CommRingCat.ofHom (algebraMap k A)))).appTop := by
  intros; apply _root_.FermatProofs.S_AlgebraicGeometry_bijective_appTop_pullback_snd_of_bijective_appTop.GlobalSectionsBaseChange.isPushout_appTop <;> assumption
end S_AlgebraicGeometry_isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat
end FermatProofs

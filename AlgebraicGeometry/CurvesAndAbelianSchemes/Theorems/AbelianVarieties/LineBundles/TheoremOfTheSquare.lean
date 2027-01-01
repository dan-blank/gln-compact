import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.InvertibleSheaf.CubePullbackFormulaMonoidal
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_forall_nonempty_pullback_translate_tensor_iso_monoidalV2

namespace AlgebraicGeometry p2m_export "AlgebraicGeometry" "IsProper Scheme.Modules.pullback Spec Scheme Smooth Scheme.Modules.pullbackId Scheme.Modules GeometricallyConnected Scheme.Modules.pullbackComp Scheme.Modules.IsInvertible Scheme.Modules.pullbackTensorObjIso Scheme.Modules.pullbackTensorUnitObjIso Scheme.Modules.nonempty_pullback_mul_mul_tensor_iso_monoidalV2 Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_field_monoidalV2" namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "Modules.pullback mk Modules.pullbackId Modules isoOfEq Modules.pullbackComp" namespace Modules p2m_export "AlgebraicGeometry.Scheme.Modules" "pullback pullbackId pullbackComp" end Modules end Scheme end AlgebraicGeometry
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules" in
alias AlgebraicGeometry.Scheme.Modules.nonempty_pullback_mul_mul_tensor_iso := AlgebraicGeometry.Scheme.Modules.nonempty_pullback_mul_mul_tensor_iso_monoidalV2
namespace AlgebraicGeometry p2m_export "AlgebraicGeometry" "IsProper Scheme.Modules.pullback Spec Scheme Smooth Scheme.Modules.pullbackId Scheme.Modules GeometricallyConnected Scheme.Modules.pullbackComp" namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "Modules.pullback mk Modules.pullbackId Modules isoOfEq Modules.pullbackComp" namespace Modules p2m_export "AlgebraicGeometry.Scheme.Modules" "pullback pullbackId pullbackComp" namespace IsInvertible p2m_export "AlgebraicGeometry.Scheme.Modules.IsInvertible" "pullback mk" end IsInvertible end Modules end Scheme end AlgebraicGeometry
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.IsInvertible" in
alias AlgebraicGeometry.Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_field := AlgebraicGeometry.Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_field_monoidalV2


universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry~Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_field FermatProofs.S_AlgebraicGeometry_Scheme_Modules_forall_nonempty_pullback_translate_tensor_iso_monoidalV2.AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory"

open scoped CategoryTheory.MonObj

noncomputable section

namespace TheoremOfTheSquare

section Skel

variable {C : Type*} [Category C] [MonoidalCategory C]

theorem cls_tensor (A B : C) : toSkeleton (A ⊗ B) = toSkeleton A * toSkeleton B :=
  Skeleton.toSkeleton_tensorObj A B

theorem cls_unit : toSkeleton (𝟙_ C) = (1 : Skeleton C) := Skeleton.one_eq.symm

theorem cls_congr {A B : C} (e : A ≅ B) : toSkeleton A = toSkeleton B :=
  toSkeleton_eq_toSkeleton_iff.mpr ⟨e⟩

theorem cls_of_nonempty {A B : C} (e : Nonempty (A ≅ B)) : toSkeleton A = toSkeleton B :=
  toSkeleton_eq_toSkeleton_iff.mpr e

end Skel

section Pull

variable {S T V : Scheme.{u}}

noncomputable abbrev pullbackClass₂ (φ : S ⟶ T) (A : T.Modules) : Skeleton S.Modules :=
  toSkeleton ((Scheme.Modules.pullback φ).obj A)

theorem pullbackClass_unit (φ : S ⟶ T) : pullbackClass₂ φ (𝟙_ T.Modules) = 1 := by
  rw [pullbackClass₂, cls_congr (Scheme.Modules.pullbackTensorUnitObjIso φ), cls_unit]

theorem pullbackClass_comp (φ : S ⟶ T) (ψ : T ⟶ V) (A : V.Modules) :
    pullbackClass₂ φ ((Scheme.Modules.pullback ψ).obj A) = pullbackClass₂ (φ ≫ ψ) A :=
  cls_congr ((Scheme.Modules.pullbackComp φ ψ).app A)

theorem pullbackClass_id (A : T.Modules) : pullbackClass₂ (𝟙 T) A = toSkeleton A :=
  cls_congr ((Scheme.Modules.pullbackId T).app A)

theorem pullbackClass_congr_obj (φ : S ⟶ T) {A B : T.Modules} (h : toSkeleton A = toSkeleton B) :
    pullbackClass₂ φ A = pullbackClass₂ φ B :=
  cls_congr ((Scheme.Modules.pullback φ).mapIso (Skeleton.isoOfEq h))

theorem pullbackClass_eq_one_of_class_eq_one (φ : S ⟶ T) {A : T.Modules} (h : toSkeleton A = 1) :
    pullbackClass₂ φ A = 1 := by
  rw [pullbackClass_congr_obj φ (h.trans cls_unit.symm), pullbackClass_unit]

end Pull

section Main

variable (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)] (L : X.Modules)

noncomputable abbrev Λ {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ Over.mk t) : Skeleton T.left.Modules :=
  pullbackClass₂ g.left L

theorem Λ_const (hL : Scheme.Modules.IsInvertible L) (T : Over (Spec (CommRingCat.of k)))
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    Λ k t L (toUnit T ≫ x) = 1 := by
  rw [Λ, Over.comp_left, ← pullbackClass_comp]
  apply pullbackClass_eq_one_of_class_eq_one
  have htriv := Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_field k
    ((Scheme.Modules.pullback x.left).obj L) (hL.pullback _)
  exact (cls_of_nonempty htriv).trans cls_unit

theorem Λ_id : Λ k t L (𝟙 (Over.mk t)) = toSkeleton L := by
  rw [Λ, Over.id_left]
  exact pullbackClass_id L

theorem main (hsm : Smooth t) (hpr : IsProper t) (hgc : GeometricallyConnected t)
    (hL : Scheme.Modules.IsInvertible L)
    (x y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    Nonempty (
      (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ x)).left).obj L ⊗
      (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ y)).left).obj L ≅
      (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ (x * y))).left).obj L ⊗
      L) := by
  apply toSkeleton_eq_toSkeleton_iff.mp
  have hcube := Scheme.Modules.nonempty_pullback_mul_mul_tensor_iso k t hsm hpr hgc L hL
    (𝟙 (Over.mk t)) (toUnit (Over.mk t) ≫ x) (toUnit (Over.mk t) ≫ y)
  have e := cls_of_nonempty hcube
  simp only [cls_tensor] at e
  change Λ k t L _ * (Λ k t L _ * (Λ k t L _ * Λ k t L _)) = Λ k t L _ * (Λ k t L _ * Λ k t L _) at e
  rw [Λ_id, Λ_const k t L hL, Λ_const k t L hL, ← MonObj.comp_mul, Λ_const k t L hL, mul_one, mul_one, mul_one,
    mul_assoc (𝟙 (Over.mk t)), ← MonObj.comp_mul] at e
  rw [cls_tensor, cls_tensor]
  exact e.symm

end Main

end TheoremOfTheSquare

end

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)]
    (hsm : Smooth t) (hpr : IsProper t) (hgc : GeometricallyConnected t)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (x y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    Nonempty (
      (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ x)).left).obj L ⊗
      (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ y)).left).obj L ≅
      (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ (x * y))).left).obj L ⊗
      L) :=
  TheoremOfTheSquare.main k t L hsm hpr hgc hL x y
end S_AlgebraicGeometry_Scheme_Modules_forall_nonempty_pullback_translate_tensor_iso_monoidalV2
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

open scoped CategoryTheory.MonObj

theorem AlgebraicGeometry.Scheme.Modules.forall_nonempty_pullback_translate_tensor_iso_monoidalV2
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)]
    (hsm : Smooth t) (hpr : IsProper t) (hgc : GeometricallyConnected t)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (x y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    Nonempty (
      (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ x)).left).obj L ⊗
      (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ y)).left).obj L ≅
      (Scheme.Modules.pullback (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ (x * y))).left).obj L ⊗
      L) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_forall_nonempty_pullback_translate_tensor_iso_monoidalV2.solution
end

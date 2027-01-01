import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativePicard.RepresentabilityAlgebraicallyClosed
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Rigidity.RigidityLemmaFactorization
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RigidifiedLineBundles.PicardTrivialFromPoints
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothProper.ConnectingPointsProper
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.SmoothGeometricallyConnected
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.InvertibleSheaf.CubePullbackFormulaMonoidal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.TheoremOfTheCube
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.SymmetricMultiplicationPullback
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one


universe u

noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian"

namespace TheoremOfTheCubeCurve

section Triv

variable {S T V : Scheme.{u}}

theorem Triv.comp (φ : S ⟶ T) {ψ : T ⟶ V} {A : V.Modules} (h : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.Triv ψ A) : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.Triv (φ ≫ ψ) A :=
  (FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.triv_comp_iff φ ψ A).mpr (FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.Triv.of_iso_unit φ h.some)

end Triv

section Slices

variable {k : Type u} [Field k]

local notation "Sk" => Spec (CommRingCat.of k)

end Slices

section Main

variable (k : Type u) [Field k] [IsAlgClosed k]

local notation "Sk" => Spec (CommRingCat.of k)

variable (C Y Z : Over (Spec (CommRingCat.of k)))
  [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left] [IsProper Y.hom] [IsIntegral Y.left]
  [LocallyOfFiniteType Z.hom] [IsIntegral Z.left]
  (c₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ C) (y₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Y)
  (z₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Z)
  (L : (C ⊗ Y ⊗ Z).left.Modules) (hL : Scheme.Modules.IsInvertible L)
  (h₁ : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.Triv (FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.slice₁ C (Y ⊗ Z) c₀).left L) (h₂ : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.Triv (FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.slice₂ C Y Z y₀).left L)
  (h₃ : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.Triv (FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.slice₃ C Y Z z₀).left L)

end Main

end TheoremOfTheCubeCurve

end

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory"

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2 (TheoremOfTheCubeCurve.main)
theorem _root_.AlgebraicGeometry.Scheme.Modules.nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one
    (k : Type u) [Field k] [IsAlgClosed k] (C Y Z : Over (Spec (CommRingCat.of k)))
    [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left] [IsProper Y.hom] [IsIntegral Y.left]
    [LocallyOfFiniteType Z.hom] [IsIntegral Z.left]
    (c₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ C) (y₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Y)
    (z₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Z)
    (L : (C ⊗ Y ⊗ Z).left.Modules) (hL : Scheme.Modules.IsInvertible L)
    (h₁ : Nonempty ((Scheme.Modules.pullback
      (lift (toUnit (Y ⊗ Z) ≫ c₀) (𝟙 (Y ⊗ Z)) : Y ⊗ Z ⟶ C ⊗ Y ⊗ Z).left).obj L ≅ 𝟙_ _))
    (h₂ : Nonempty ((Scheme.Modules.pullback
      (lift (fst C Z) (lift (toUnit (C ⊗ Z) ≫ y₀) (snd C Z)) : C ⊗ Z ⟶ C ⊗ Y ⊗ Z).left).obj L ≅ 𝟙_ _))
    (h₃ : Nonempty ((Scheme.Modules.pullback
      (lift (fst C Y) (lift (snd C Y) (toUnit (C ⊗ Y) ≫ z₀)) : C ⊗ Y ⟶ C ⊗ Y ⊗ Z).left).obj L ≅ 𝟙_ _)) :
    Nonempty (L ≅ 𝟙_ _) :=
  TheoremOfTheCubeCurve.main k C Y Z c₀ y₀ z₀ L hL h₁ h₂ h₃
end S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices


universe u

noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry.RelPicard NeronModelInfra"

namespace TheoremOfTheCube

section Triv

variable {S T V : Scheme.{u}}

theorem Triv.comp (φ : S ⟶ T) {ψ : T ⟶ V} {A : V.Modules} (h : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.Triv ψ A) : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.Triv (φ ≫ ψ) A :=
  (FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.triv_comp_iff φ ψ A).mpr (FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.Triv.of_iso_unit φ h.some)

theorem triv_id_iff (A : T.Modules) : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.Triv (𝟙 T) A ↔ Nonempty (A ≅ 𝟙_ _) :=
  ⟨fun h => ⟨((Scheme.Modules.pullbackId T).app A).symm ≪≫ h.some⟩,
    fun h => ⟨(Scheme.Modules.pullbackId T).app A ≪≫ h.some⟩⟩

end Triv

section Slices

variable {k : Type u} [Field k]

local notation "Sk" => Spec (CommRingCat.of k)

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_monoidalV2.TheoremOfTheCube (swap)
theorem slice₁_swap (X Y Z : Over Sk) (y : 𝟙_ (Over Sk) ⟶ Y) :
    FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.slice₁ Y (X ⊗ Z) y ≫ swap X Y Z = FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.slice₂ X Y Z y :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_monoidalV2.TheoremOfTheCube.slice₁_swap X Y Z y

theorem slice₁_whiskerRight {C X : Over Sk} (W : Over Sk) (ψ : C ⟶ X) (p : 𝟙_ (Over Sk) ⟶ C) :
    FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.slice₁ C W p ≫ (ψ ▷ W) = FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.slice₁ X W (p ≫ ψ) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

theorem slice₂_whiskerRight {C X : Over Sk} (Y Z : Over Sk) (ψ : C ⟶ X) (y : 𝟙_ (Over Sk) ⟶ Y) :
    FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.slice₂ C Y Z y ≫ (ψ ▷ (Y ⊗ Z)) = (ψ ▷ Z) ≫ FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.slice₂ X Y Z y :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_monoidalV2.TheoremOfTheCube.slice₂_whiskerRight Y Z ψ y

theorem slice₃_whiskerRight {C X : Over Sk} (Y Z : Over Sk) (ψ : C ⟶ X) (z : 𝟙_ (Over Sk) ⟶ Z) :
    FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.slice₃ C Y Z z ≫ (ψ ▷ (Y ⊗ Z)) = (ψ ▷ Y) ≫ FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.slice₃ X Y Z z :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_monoidalV2.TheoremOfTheCube.slice₃_whiskerRight Y Z ψ z

theorem whiskerLeft_swap (X Y Z : Over Sk) (τ : 𝟙_ (Over Sk) ⟶ X ⊗ Z) :
    (Y ◁ τ) ≫ swap X Y Z = (Y ◁ (τ ≫ snd X Z)) ≫ FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.slice₁ X (Y ⊗ Z) (τ ≫ fst X Z) :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_monoidalV2.TheoremOfTheCube.whiskerLeft_swap X Y Z τ

end Slices

section Main

variable (k : Type u) [Field k] [IsAlgClosed k]

local notation "Sk" => Spec (CommRingCat.of k)

variable (X Y Z : Over (Spec (CommRingCat.of k)))
  [IsProper X.hom] [IsIntegral X.left] [IsProper Y.hom] [IsIntegral Y.left]
  [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsIntegral Z.left]
  (x₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) (y₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Y)
  (z₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Z)
  (L : (X ⊗ Y ⊗ Z).left.Modules) (hL : Scheme.Modules.IsInvertible L)
  (h₁ : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.Triv (FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.slice₁ X (Y ⊗ Z) x₀).left L) (h₂ : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.Triv (FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.slice₂ X Y Z y₀).left L)
  (h₃ : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.Triv (FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.slice₃ X Y Z z₀).left L)

include hL h₁ h₂ h₃ in
omit [IsSeparated Z.hom] [QuasiCompact Z.hom] in

theorem stepA (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) : FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.Triv (FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve.slice₁ X (Y ⊗ Z) x).left L :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_monoidalV2.TheoremOfTheCube.stepA k X Y Z x₀ y₀ z₀ L hL h₁ h₂ h₃ x

include hL h₁ h₂ h₃ in
omit [IsSeparated Z.hom] [QuasiCompact Z.hom] in

theorem main : Nonempty (L ≅ 𝟙_ _) :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_monoidalV2.TheoremOfTheCube.main k X Y Z x₀ y₀ z₀ L hL h₁ h₂ h₃

end Main

end TheoremOfTheCube

end

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory"

theorem _root_.AlgebraicGeometry.Scheme.Modules.nonempty_iso_tensorUnit_of_pullback_three_slices
    (k : Type u) [Field k] [IsAlgClosed k] (X Y Z : Over (Spec (CommRingCat.of k)))
    [IsProper X.hom] [IsIntegral X.left] [IsProper Y.hom] [IsIntegral Y.left]
    [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsIntegral Z.left]
    (x₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) (y₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Y)
    (z₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Z)
    (L : (X ⊗ Y ⊗ Z).left.Modules) (hL : Scheme.Modules.IsInvertible L)
    (h₁ : Nonempty ((Scheme.Modules.pullback
      (lift (toUnit (Y ⊗ Z) ≫ x₀) (𝟙 (Y ⊗ Z)) : Y ⊗ Z ⟶ X ⊗ Y ⊗ Z).left).obj L ≅ 𝟙_ _))
    (h₂ : Nonempty ((Scheme.Modules.pullback
      (lift (fst X Z) (lift (toUnit (X ⊗ Z) ≫ y₀) (snd X Z)) : X ⊗ Z ⟶ X ⊗ Y ⊗ Z).left).obj L ≅ 𝟙_ _))
    (h₃ : Nonempty ((Scheme.Modules.pullback
      (lift (fst X Y) (lift (snd X Y) (toUnit (X ⊗ Y) ≫ z₀)) : X ⊗ Y ⟶ X ⊗ Y ⊗ Z).left).obj L ≅ 𝟙_ _)) :
    Nonempty (L ≅ 𝟙_ _) :=
  TheoremOfTheCube.main k X Y Z x₀ y₀ z₀ L hL h₁ h₂ h₃
end S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso


universe u

noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory"

open scoped CategoryTheory.MonObj

namespace CubeGroupLawReduction

section Pull

variable {S T V : Scheme.{u}}

open FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_mul_mul_tensor_iso_tensor_pullback_one_of_commRing.TheoremOfCubeClasses (pullbackClass₂)
open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso_monoidalV2.CubeGroupLawReduction (cls_congr cls_unit)
theorem pullbackClass_unit (φ : S ⟶ T) : pullbackClass₂ φ (𝟙_ T.Modules) = 1 := by
  rw [pullbackClass₂, cls_congr (Scheme.Modules.pullbackTensorUnitObjIso φ), cls_unit]

open FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_mul_mul_tensor_iso_tensor_pullback_one_of_commRing.TheoremOfCubeClasses (pullbackClass_congr_obj)
theorem pullbackClass_eq_one_of_class_eq_one (φ : S ⟶ T) {A : T.Modules} (h : toSkeleton A = 1) :
    pullbackClass₂ φ A = 1 := by
  rw [pullbackClass_congr_obj φ (h.trans cls_unit.symm), pullbackClass_unit]

end Pull

section Main

variable (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)] (L : X.Modules)

open FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_mul_mul_tensor_iso_tensor_pullback_one_of_commRing.TheoremOfCubeClasses (pullbackClass₂)
noncomputable abbrev Λ {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ Over.mk t) : Skeleton T.left.Modules :=
  pullbackClass₂ g.left L

open FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_mul_mul_tensor_iso_tensor_pullback_one_of_commRing.TheoremOfCubeClasses (pullbackClass_comp)
open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso_monoidalV2.CubeGroupLawReduction (P)
theorem Λ_comp {T T' : Over (Spec (CommRingCat.of k))} (σ : T' ⟶ T) (g : T ⟶ Over.mk t) :
    pullbackClass₂ σ.left (P k t L g) = Λ k t L (σ ≫ g) := by
  rw [Λ, Over.comp_left]; exact pullbackClass_comp _ _ _

theorem Λ_one (hL : Scheme.Modules.IsInvertible L) (T : Over (Spec (CommRingCat.of k))) :
    Λ k t L (1 : T ⟶ Over.mk t) = 1 :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso_monoidalV2.CubeGroupLawReduction.Λ_one k t L hL T

open FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_mul_mul_tensor_iso_tensor_pullback_one_of_commRing.TheoremOfCubeClasses (pullbackClass_tensor)
open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso_monoidalV2.CubeGroupLawReduction (A3 M₁ p₁ p₂ p₃)
theorem pullbackClass_cubeOddFactor {T : Over (Spec (CommRingCat.of k))} (σ : T ⟶ A3 k t) (a b c : T ⟶ Over.mk t)
    (ha : σ ≫ p₁ k t = a) (hb : σ ≫ p₂ k t = b) (hc : σ ≫ p₃ k t = c) :
    pullbackClass₂ σ.left (M₁ k t L) =
      Λ k t L (a * b * c) * (Λ k t L a * (Λ k t L b * Λ k t L c)) := by
  rw [M₁, pullbackClass_tensor, pullbackClass_tensor, pullbackClass_tensor, Λ_comp, Λ_comp, Λ_comp, Λ_comp,
    MonObj.comp_mul, MonObj.comp_mul, ha, hb, hc]

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso_monoidalV2.CubeGroupLawReduction (M₂)
theorem pullbackClass_cubeEvenFactor {T : Over (Spec (CommRingCat.of k))} (σ : T ⟶ A3 k t) (a b c : T ⟶ Over.mk t)
    (ha : σ ≫ p₁ k t = a) (hb : σ ≫ p₂ k t = b) (hc : σ ≫ p₃ k t = c) :
    pullbackClass₂ σ.left (M₂ k t L) =
      Λ k t L (a * b) * (Λ k t L (a * c) * Λ k t L (b * c)) := by
  rw [M₂, pullbackClass_tensor, pullbackClass_tensor, Λ_comp, Λ_comp, Λ_comp,
    MonObj.comp_mul, MonObj.comp_mul, MonObj.comp_mul, ha, hb, hc]

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso_monoidalV2.CubeGroupLawReduction (σ₁)
theorem pullbackClass_firstFace_eq (hL : Scheme.Modules.IsInvertible L) :
    pullbackClass₂ (σ₁ k t).left (M₁ k t L) =
      pullbackClass₂ (σ₁ k t).left (M₂ k t L) :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso_monoidalV2.CubeGroupLawReduction.pullbackClass_firstFace_eq k t L hL

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso_monoidalV2.CubeGroupLawReduction (σ₂)
theorem pullbackClass_secondFace_eq (hL : Scheme.Modules.IsInvertible L) :
    pullbackClass₂ (σ₂ k t).left (M₁ k t L) =
      pullbackClass₂ (σ₂ k t).left (M₂ k t L) :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso_monoidalV2.CubeGroupLawReduction.pullbackClass_secondFace_eq k t L hL

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso_monoidalV2.CubeGroupLawReduction (σ₃)
theorem pullbackClass_thirdFace_eq (hL : Scheme.Modules.IsInvertible L) :
    pullbackClass₂ (σ₃ k t).left (M₁ k t L) =
      pullbackClass₂ (σ₃ k t).left (M₂ k t L) :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso_monoidalV2.CubeGroupLawReduction.pullbackClass_thirdFace_eq k t L hL

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso_monoidalV2.CubeGroupLawReduction (N)
theorem slice_trivial (hL : Scheme.Modules.IsInvertible L) {T : Over (Spec (CommRingCat.of k))}
    (σ : T ⟶ A3 k t)
    (h : pullbackClass₂ σ.left (M₁ k t L) = pullbackClass₂ σ.left (M₂ k t L)) :
    Nonempty ((Scheme.Modules.pullback σ.left).obj (N k t L) ≅ 𝟙_ _) :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso_monoidalV2.CubeGroupLawReduction.slice_trivial k t L hL σ h

end Main

end CubeGroupLawReduction

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso_monoidalV2 (CubeGroupLawReduction.main)
theorem _root_.AlgebraicGeometry.Scheme.Modules.nonempty_pullback_mul_mul_tensor_iso
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)]
    (hsm : Smooth t) (hpr : IsProper t) (hgc : GeometricallyConnected t)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    {Y : Over (Spec (CommRingCat.of k))} (f g h : Y ⟶ Over.mk t) :
    Nonempty (
      (Scheme.Modules.pullback (f * g * h).left).obj L ⊗ (Scheme.Modules.pullback f.left).obj L ⊗
          (Scheme.Modules.pullback g.left).obj L ⊗ (Scheme.Modules.pullback h.left).obj L ≅
        (Scheme.Modules.pullback (f * g).left).obj L ⊗ (Scheme.Modules.pullback (f * h).left).obj L ⊗
          (Scheme.Modules.pullback (g * h).left).obj L) := by
  intros; apply _root_.FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_schemeNsmul_iso_tensorPow_sq_of_isSymmetric_monoidalV2.AlgebraicGeometry.Scheme.Modules.nonempty_pullback_mul_mul_tensor_iso <;> assumption

end
end S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso
end FermatProofs

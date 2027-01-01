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

end Triv

section Slices

variable {k : Type u} [Field k]

local notation "Sk" => Spec (CommRingCat.of k)

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_monoidalV2.TheoremOfTheCube (swap)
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

theorem main : Nonempty (L ≅ 𝟙_ _) :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_monoidalV2.TheoremOfTheCube.main k X Y Z x₀ y₀ z₀ L hL h₁ h₂ h₃

end Main

end TheoremOfTheCube

end

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory"

end S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso


universe u

noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory"

open scoped CategoryTheory.MonObj

namespace CubeGroupLawReduction

section Main

variable (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)] (L : X.Modules)

open FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_mul_mul_tensor_iso_tensor_pullback_one_of_commRing.TheoremOfCubeClasses (pullbackClass₂)
noncomputable abbrev Λ {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ Over.mk t) : Skeleton T.left.Modules :=
  pullbackClass₂ g.left L

open FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_mul_mul_tensor_iso_tensor_pullback_one_of_commRing.TheoremOfCubeClasses (pullbackClass_comp)
open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso_monoidalV2.CubeGroupLawReduction (P)
open FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_mul_mul_tensor_iso_tensor_pullback_one_of_commRing.TheoremOfCubeClasses (pullbackClass_tensor)
open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso_monoidalV2.CubeGroupLawReduction (A3 M₁ p₁ p₂ p₃)
open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso_monoidalV2.CubeGroupLawReduction (M₂)
open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso_monoidalV2.CubeGroupLawReduction (σ₁)
open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso_monoidalV2.CubeGroupLawReduction (σ₂)
open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso_monoidalV2.CubeGroupLawReduction (σ₃)
open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso_monoidalV2.CubeGroupLawReduction (N)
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

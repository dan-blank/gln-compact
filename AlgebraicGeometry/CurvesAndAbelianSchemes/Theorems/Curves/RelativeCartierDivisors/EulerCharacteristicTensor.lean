import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleIdealSheaves.EulerCharacteristicTwist
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativeCartierDivisors.IdealInvertible
namespace FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_eulerChar_tensor_lineBundle_eq


universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

theorem solution
    {k : Type u} [Field k] {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f]
    (x : Spec (CommRingCat.of k) ⟶ S) {r : ℕ} (D : RelEffCartierDiv f r x)
    (L : (pullback f x).Modules) (hL : Scheme.Modules.IsInvertible L)
    (𝒱 : (pullback f x).TwoAffineOpenCover) :
    (Module.finrank k (𝒱.sectionsOf (pullback.snd f x) (L ⊗ D.lineBundle)).H0 : ℤ)
        - Module.finrank k (𝒱.sectionsOf (pullback.snd f x) (L ⊗ D.lineBundle)).H1
      = (Module.finrank k (𝒱.sectionsOf (pullback.snd f x) L).H0 : ℤ)
        - Module.finrank k (𝒱.sectionsOf (pullback.snd f x) L).H1 + r :=
  AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible.eulerChar_sectionsOf_tensor_invModule_eq
    (pullback.snd f x) D.isInvertible_I D.isFinite D.finrank_eq L hL 𝒱
end S_AlgebraicGeometry_RelEffCartierDiv_eulerChar_tensor_lineBundle_eq
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.RelEffCartierDiv.eulerChar_tensor_lineBundle_eq
    {k : Type u} [Field k] {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f]
    (x : Spec (CommRingCat.of k) ⟶ S) {r : ℕ} (D : RelEffCartierDiv f r x)
    (L : (pullback f x).Modules) (hL : Scheme.Modules.IsInvertible L)
    (𝒱 : (pullback f x).TwoAffineOpenCover) :
    (Module.finrank k (𝒱.sectionsOf (pullback.snd f x) (L ⊗ D.lineBundle)).H0 : ℤ)
        - Module.finrank k (𝒱.sectionsOf (pullback.snd f x) (L ⊗ D.lineBundle)).H1
      = (Module.finrank k (𝒱.sectionsOf (pullback.snd f x) L).H0 : ℤ)
        - Module.finrank k (𝒱.sectionsOf (pullback.snd f x) L).H1 + r := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_eulerChar_tensor_lineBundle_eq.solution
end

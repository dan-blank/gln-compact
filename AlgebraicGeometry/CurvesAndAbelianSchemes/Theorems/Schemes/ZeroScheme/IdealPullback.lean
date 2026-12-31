import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.RingTheory.LocalProperties.Submodule
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.CoefficientIdeal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasiCoherent.BasicOpenLocalization
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RigidifiedLineBundles.PicardCompatibleIsomorphismExists
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.IdealPullbackMonoidal
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite"

noncomputable section

namespace ZeroSchemeBC

p2m_open "AlgebraicGeometry AlgebraicGeometry.Scheme.Modules"

variable {X X' : Scheme.{u}} (F : X' ⟶ X) {M : X.Modules} (s : 𝟙_ X.Modules ⟶ M)

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq.ZeroSchemeLoc (cf sAt)
open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal_monoidalV2.ZeroSchemeBC (V₀_eq triv)
lemma app_triv_sAt {U : X.Opens} (τ : M.restrict U.ι ≅ 𝟙_ (U : Scheme.{u}).Modules)
    {Ω : X'.Opens} (hΩ : Ω ≤ F ⁻¹ᵁ U) :
    (triv F τ hΩ).hom.app ((Ω.ι ≫ F) ⁻¹ᵁ U) (sAt (pullbackSection F s) Ω ((Ω.ι ≫ F) ⁻¹ᵁ U)) =
      (𝟙_ (Ω : Scheme.{u}).Modules).presheaf.map (eqToHom (V₀_eq F hΩ)).op
        (toUnitSection ((F.resLE U Ω hΩ) ⁻¹ᵁ (U.ι ⁻¹ᵁ U))
          ((F.resLE U Ω hΩ).app (U.ι ⁻¹ᵁ U) (cf s τ.hom (U.ι ⁻¹ᵁ U)))) :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal_monoidalV2.ZeroSchemeBC.app_triv_sAt F s τ hΩ

end ZeroSchemeBC

end

end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal
end FermatProofs
end

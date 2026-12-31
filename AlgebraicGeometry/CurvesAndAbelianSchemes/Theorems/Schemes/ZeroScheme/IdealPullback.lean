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

namespace ZeroSchemeLoc

p2m_open "AlgebraicGeometry AlgebraicGeometry.Scheme.Modules"

variable {X : Scheme.{u}} {M : X.Modules} (s : 𝟙_ X.Modules ⟶ M) (U : X.Opens)

lemma restrict_smul (V : (U : Scheme.{u}).Opens) (r : Γ((U : Scheme.{u}), V))
    (m : Γ(M.restrict U.ι, V)) :
    r • m = (id r : Γ(X, U.ι ''ᵁ V)) • (id m : Γ(M, U.ι ''ᵁ V)) := by
  change ((U.ι.appIso V).inv.hom r) • (id m : Γ(M, U.ι ''ᵁ V)) = _
  rw [Scheme.Opens.ι_appIso]
  rfl

variable {U} in

lemma app_smul' {N : (U : Scheme.{u}).Modules} (φ : M.restrict U.ι ⟶ N) (V : (U : Scheme.{u}).Opens)
    (r : Γ(X, U.ι ''ᵁ V)) (m : Γ(M, U.ι ''ᵁ V)) :
    φ.app V (r • m) = (id r : Γ((U : Scheme.{u}), V)) • φ.app V m := by
  have h := Scheme.Modules.Hom.app_smul φ (id r : Γ((U : Scheme.{u}), V))
    (id m : Γ(M.restrict U.ι, V))
  rw [restrict_smul] at h
  exact h

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq.ZeroSchemeLoc (coord)
variable {U} in

lemma coord_smul (φ : M.restrict U.ι ⟶ 𝟙_ (U : Scheme.{u}).Modules) (V : (U : Scheme.{u}).Opens)
    (r : Γ(X, U.ι ''ᵁ V)) (m : Γ(M, U.ι ''ᵁ V)) :
    coord φ V (r • m) = r * coord φ V m := by
  unfold coord
  rw [app_smul']
  rfl

variable {U} in

def gen (τ : M.restrict U.ι ≅ 𝟙_ (U : Scheme.{u}).Modules) (V : (U : Scheme.{u}).Opens) :
    Γ(M, U.ι ''ᵁ V) :=
  τ.inv.app V (toUnitSection V 1)

variable {U}

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isLocalization_basicOpen_of_locallyTrivial.AlgebraicGeometry.Scheme.Modules.LocTriv (hat_eq)
def resM {W : X.Opens} (hW : W ≤ U) : Γ(M, U.ι ''ᵁ (U.ι ⁻¹ᵁ W)) ⟶ Γ(M, W) :=
  M.presheaf.map (homOfLE (hat_eq _ hW).ge).op

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2.ZeroSchemeLoc (resM' resX)
def tX (φ : M.restrict U.ι ⟶ 𝟙_ (U : Scheme.{u}).Modules) {W : X.Opens} (hW : W ≤ U)
    (m : Γ(M, W)) : Γ(X, W) :=
  resX hW (coord φ (U.ι ⁻¹ᵁ W) (resM' hW m))

def eX (τ : M.restrict U.ι ≅ 𝟙_ (U : Scheme.{u}).Modules) {W : X.Opens} (hW : W ≤ U) : Γ(M, W) :=
  resM hW (gen τ (U.ι ⁻¹ᵁ W))

end ZeroSchemeLoc

end

noncomputable section

namespace PullSections

p2m_open "AlgebraicGeometry AlgebraicGeometry.Scheme.Modules"

variable {X X' : Scheme.{u}} (F : X' ⟶ X)

end PullSections

end

noncomputable section

namespace ZeroSchemeBC

p2m_open "AlgebraicGeometry AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal.PullSections FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal.ZeroSchemeLoc"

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

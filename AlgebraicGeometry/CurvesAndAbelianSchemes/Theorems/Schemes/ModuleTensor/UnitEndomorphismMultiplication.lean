import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.MonoidalLocalization
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_unitHom_app_eq_mul

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

theorem solution
    {X : Scheme.{u}} (c : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules) (U : X.Opens) (m : Γ(𝟙_ X.Modules, U)) :
    (show Γ(X, U) from c.app U m) =
      X.presheaf.map (homOfLE (le_top (a := U))).op (show Γ(X, ⊤) from c.app ⊤ (1 : Γ(X, ⊤))) *
        (show Γ(X, U) from m) := by

  have hnat0 := ConcreteCategory.congr_hom (c.mapPresheaf.naturality (homOfLE (le_top (a := U))).op)
    (show Γ(𝟙_ X.Modules, ⊤) from (1 : Γ(X, ⊤)))
  have hnat : c.app U ((𝟙_ X.Modules).presheaf.map (homOfLE (le_top (a := U))).op
      (show Γ(𝟙_ X.Modules, ⊤) from (1 : Γ(X, ⊤)))) =
      (𝟙_ X.Modules).presheaf.map (homOfLE (le_top (a := U))).op
        (c.app ⊤ (show Γ(𝟙_ X.Modules, ⊤) from (1 : Γ(X, ⊤)))) := hnat0
  have h1U : (𝟙_ X.Modules).presheaf.map (homOfLE (le_top (a := U))).op (show Γ(𝟙_ X.Modules, ⊤) from (1 : Γ(X, ⊤))) =
      (show Γ(𝟙_ X.Modules, U) from (1 : Γ(X, U))) := by
    change X.presheaf.map (homOfLE (le_top (a := U))).op (1 : Γ(X, ⊤)) = (1 : Γ(X, U))
    exact map_one _
  have e1 : ((show Γ(X, U) from m) • (show Γ(𝟙_ X.Modules, U) from (1 : Γ(X, U))) : Γ(𝟙_ X.Modules, U)) = m :=
    mul_one (show Γ(X, U) from m)
  conv_lhs => rw [← e1]
  rw [Scheme.Modules.Hom.app_smul]
  change (show Γ(X, U) from m) * (show Γ(X, U) from c.app U (show Γ(𝟙_ X.Modules, U) from (1 : Γ(X, U)))) = _
  rw [mul_comm]
  congr 1
  rw [← h1U, hnat]
  rfl
end S_AlgebraicGeometry_Scheme_Modules_unitHom_app_eq_mul
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.unitHom_app_eq_mul
    {X : Scheme.{u}} (c : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules) (U : X.Opens) (m : Γ(𝟙_ X.Modules, U)) :
    (show Γ(X, U) from c.app U m) =
      X.presheaf.map (homOfLE (le_top (a := U))).op (show Γ(X, ⊤) from c.app ⊤ (1 : Γ(X, ⊤))) *
        (show Γ(X, U) from m) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_unitHom_app_eq_mul.solution
end

import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensor
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.TensorSectionsMonoidal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyFree.FreeOfSectionBasis
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasiCoherent.BasicOpenLocalization
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory Opposite TensorProduct TopologicalSpace"

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Hom Scheme.Hom.image_preimage_eq_opensRange_inf Scheme Scheme.Modules Scheme.Opens Scheme.Opens.ι_image_top Scheme.Modules.map_smul Scheme.Opens.opensRange_ι Scheme.Modules.tensorSections Scheme.Modules.IsFrameOn"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "forget ringCatSheaf Hom Γ Hom.image_preimage_eq_opensRange_inf Modules Opens Opens.ι_image_top grothendieckTopology Modules.map_smul Opens.opensRange_ι restrict PresheafOfModules Modules.tensorSections Modules.map_homOfLE_tensorSections Modules.IsFrameOn"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "hom_ext toPresheaf pushforward presheaf Hom restrict map_smul tensor tensorSectionsHom tensorSections map_homOfLE_tensorSections IsFrameOn"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

namespace FrameTensor

variable {X : Scheme.{u}}

section smulHom

variable (N : X.Modules) (W : X.Opens) (τ : Γ(N, W))

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_iso_free_of_forall_exists_basis.AlgebraicGeometry.Scheme.Modules.FrameBridge (image_le restrictFunctor' secX)
def smulSectionHom : SheafOfModules.unit ((W : X.Opens) : Scheme.{u}).ringCatSheaf ⟶
    (restrictFunctor' W).obj N :=
  ⟨{ app := fun W' => ModuleCat.ofHom
      { toFun := fun a =>
          (secX W W'.unop a • N.presheaf.map (homOfLE (image_le W W'.unop)).op τ : Γ(N, W.ι ''ᵁ W'.unop))
        map_add' := fun a b => add_smul (secX W W'.unop a) (secX W W'.unop b) _
        map_smul' := fun r a => mul_smul (secX W W'.unop r) (secX W W'.unop a) _ }
     naturality := fun {W' W''} i => by
       apply ModuleCat.hom_ext
       apply LinearMap.ext
       intro a
       show secX W W''.unop (X.presheaf.map (W.ι.opensFunctor.map i.unop).op (secX W W'.unop a)) •
           N.presheaf.map (homOfLE (image_le W W''.unop)).op τ =
         N.presheaf.map (W.ι.opensFunctor.map i.unop).op
           (secX W W'.unop a • N.presheaf.map (homOfLE (image_le W W'.unop)).op τ)
       rw [Scheme.Modules.map_smul]
       congr 1
       change _ = (N.presheaf.map _ ≫ N.presheaf.map _) τ
       rw [← N.presheaf.map_comp]
       rfl }⟩

lemma smulSectionHom_app_apply (W' : (((W : X.Opens) : Scheme.{u}).Opens)ᵒᵖ) (a : Γ(W, W'.unop)) :
    (smulSectionHom N W τ).val.app W' a =
      secX W W'.unop a • N.presheaf.map (homOfLE (image_le W W'.unop)).op τ := rfl

variable {N W τ}

lemma bijective_smul_of_isIso (h : IsIso (smulSectionHom N W τ)) :
    Function.Bijective fun g : Γ(X, W) => g • τ :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections_monoidalV2.AlgebraicGeometry.Scheme.Modules.FrameTensor.bijective_smul_of_isIso h

end smulHom

section main

variable {L M : X.Modules} {U V : X.Opens} {s : Γ(L, U)} {t : Γ(M, U)}

variable (W : X.Opens) (hWU : W ≤ U)

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections_monoidalV2.AlgebraicGeometry.Scheme.Modules.FrameTensor (resL tensorSectionsApp τW)
lemma map_τW (W' : X.Opens) (h : W' ≤ W) :
    (L ⊗ M).presheaf.map (homOfLE h).op (τW (s := s) (t := t) W hWU) =
      tensorSectionsApp L M W' ((resL (s := s) W hWU W' h : L.val.obj (op W')) ⊗ₜ[Γ(X, W')]
        (FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections_monoidalV2.AlgebraicGeometry.Scheme.Modules.FrameTensor.resL (s := t) W hWU W' h : M.val.obj (op W'))) :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections_monoidalV2.AlgebraicGeometry.Scheme.Modules.FrameTensor.map_τW W hWU W' h

theorem isIso_smulSectionHom (hs : IsFrameOn s V) (ht : IsFrameOn t V) (hWV : W ≤ V) :
    IsIso (smulSectionHom (L ⊗ M) W (τW (s := s) (t := t) W hWU)) :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections_monoidalV2.AlgebraicGeometry.Scheme.Modules.FrameTensor.isIso_smulSectionHom W hWU hs ht hWV

end main

end FrameTensor
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections.AlgebraicGeometry.Scheme.Modules.FrameTensor"

end AlgebraicGeometry.Scheme.Modules
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections.AlgebraicGeometry.Scheme.Modules.FrameTensor FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections.AlgebraicGeometry.Scheme.Modules"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections.AlgebraicGeometry.Scheme.Modules.FrameTensor FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections.AlgebraicGeometry.Scheme"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections.AlgebraicGeometry.Scheme.Modules.FrameTensor FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections.AlgebraicGeometry"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections.AlgebraicGeometry.Scheme.Modules.FrameTensor FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections.AlgebraicGeometry.Scheme FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections.AlgebraicGeometry.Scheme.Modules"

end S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_tensorSections
end FermatProofs
end
section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsFrameOn.tensorSections
    {X : AlgebraicGeometry.Scheme.{u}} {L M : X.Modules} {U V : X.Opens}
    {s : Γ(L, U)} {t : Γ(M, U)}
    (hs : AlgebraicGeometry.Scheme.Modules.IsFrameOn s V)
    (ht : AlgebraicGeometry.Scheme.Modules.IsFrameOn t V) :
    AlgebraicGeometry.Scheme.Modules.IsFrameOn
      (AlgebraicGeometry.Scheme.Modules.tensorSections s t) V := by p2m_exact_reverting @_root_.AlgebraicGeometry.Scheme.Modules.IsFrameOn.tensorSections_monoidalV2
end

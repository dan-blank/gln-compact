import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.ProjectionMorphism
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModuleTensor.TensorHomTensorSections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackLocalSection
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModuleTensor.SheafifyTensorSections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.InternalHomSections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModuleBaseChange.OpenImmersion
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModuleTensor.LeftUnitorSections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.PullbackMonoidal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModuleDescent.OpenCoverEssentiallySurjective
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.CompLocalSection
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.TensorUnitIsoUnitSection
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.IdealTensorProduct
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullback_map_projectionMorphism_comp_counit

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry"

theorem solution
    {Z X : Scheme.{u}} (i : Z ⟶ X) (F : X.Modules) :
    (Scheme.Modules.pullback i).map (Scheme.Modules.projectionMorphism i F) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction i).counit.app ((Scheme.Modules.pullback i).obj F) =
      Scheme.Modules.projectionMorphismMate i F := by
  have h := Adjunction.homEquiv_counit (adj := Scheme.Modules.pullbackPushforwardAdjunction i)
    (g := Scheme.Modules.projectionMorphism i F)
  rw [Scheme.Modules.projectionMorphism_def, Equiv.symm_apply_apply] at h
  rw [Scheme.Modules.projectionMorphism_def]
  exact h.symm
end S_AlgebraicGeometry_Scheme_Modules_pullback_map_projectionMorphism_comp_counit
end FermatProofs
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_whiskerRight_app_tensorSections

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry"

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules in

theorem _root_.AlgebraicGeometry.Scheme.Modules.whiskerRight_app_tensorSections
    {X : AlgebraicGeometry.Scheme.{u}} {L L' : X.Modules} (φ : L ⟶ L') (M : X.Modules) {U : X.Opens}
    (s : Γ(L, U)) (t : Γ(M, U)) :
    (φ ▷ M).app U (AlgebraicGeometry.Scheme.Modules.tensorSections s t) =
      AlgebraicGeometry.Scheme.Modules.tensorSections (φ.app U s) t := by
  rw [← MonoidalCategory.tensorHom_id, AlgebraicGeometry.Scheme.Modules.tensorHom_app_tensorSections]
  all_goals rfl
end S_AlgebraicGeometry_Scheme_Modules_whiskerRight_app_tensorSections
end FermatProofs
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isIso_pullback_map_projectionMorphism_iff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isIso_pullback_map_projectionMorphism_iff.AlgebraicGeometry Opposite TensorProduct"
p2m_open "CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal"

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.Hom.app_smul Scheme.Modules.pushforward morphismRestrict_ι Scheme.Modules.pullback Scheme.Hom Scheme.Modules.Hom.comp_app Scheme.Modules.Hom isPullback_morphismRestrict Scheme Scheme.Modules.Hom.id_app Scheme.Modules.Hom.app Scheme.Modules.pullbackPushforwardAdjunction Scheme.Modules Scheme.Hom.comp_preimage Scheme.Modules.map_smul Scheme.Modules.projectionMorphism"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.Hom.app_smul ringCatSheaf Modules.pushforward Modules.pullback Hom.id_app Hom Γ Modules.Hom.comp_app Hom.app Modules.Hom Modules.Hom.id_app Modules.Hom.app Hom.comp_app Modules.pullbackPushforwardAdjunction Modules Opens Hom.comp_preimage grothendieckTopology Modules.map_smul PresheafOfModules Modules.sheafify Modules.tensorSections Modules.unitSection Modules.sheafify_mu_app_tensorSections Modules.tensorHom_app_tensorSections Modules.projectionMorphism"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "Hom.app_smul pushforward pullback presheaf Hom.comp_app Hom Hom.id_app Hom.app pullbackCongr pullbackPushforwardAdjunction map_smul pullbackComp tensor sheafify tensorIsoSheafify pullback₀ pullbackTensorObjIso pullbackTensorUnitObjIso tensorSections unitSection pullbackLocalSection pullbackLocalSection_smul pullbackLocalSection_app app_pullbackLocalSection counit_app_pullbackLocalSection pullback_hom_ext sheafify_mu_app_tensorSections tensorHom_app_tensorSections projectionMorphismMate projectionMorphism projectionMorphism_def projectionMorphismMate_def baseChangeHom conjugateEquiv_pullbackComp_hom unit_app_app_comp_baseChangeHom_app toPMod tensor_hom_ext isIso_baseChangeHom_of_isOpenImmersion whiskerRight_app_tensorSections leftUnitor_hom_app_tensorSections"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

namespace PullbackTensorSections

variable {X Y : Scheme.{u}} (f : X ⟶ Y)



p2m_export "AlgebraicGeometry.Scheme.Modules.PullbackTensorSections" "pf"

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_leftUnitor_hom_app_tensorSections.AlgebraicGeometry.Scheme.Modules.UnitorSections (adj)
def shUnit {Z : Scheme.{u}} (A : Z.PresheafOfModules) (W : Z.Opens) (a : A.obj (op W)) :
    Γ((Modules.sheafify Z).obj A, W) :=
  ((adj Z).unit.app A).app (op W) a

example : pullback₀ f = PresheafOfModules.pullback f.toRingCatSheafHom.hom := rfl
open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection_monoidalV2.AlgebraicGeometry.Scheme.Modules.PullbackTensorSections (adj₀)
example : adj₀ f = PresheafOfModules.pullbackPushforwardAdjunction f.toRingCatSheafHom.hom := rfl
open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection_monoidalV2.AlgebraicGeometry.Scheme.Modules.PullbackTensorSections (e)
example : e f =
    Localization.Lifting.iso (Modules.sheafify Y)
      (SheafOfModules.presheafW (Opens.grothendieckTopology Y) Y.sheaf.obj)
      (pullback₀ f ⋙ Modules.sheafify X) (Modules.pullback f) := rfl

lemma sheafify_map_app_shUnit {Z : Scheme.{u}} {A A' : Z.PresheafOfModules} (g : A ⟶ A') (W : Z.Opens)
    (z : A.obj (op W)) :
    Scheme.Modules.Hom.app ((Modules.sheafify Z).map g) W (shUnit A W z) = shUnit A' W (g.app (op W) z) := by
  have h := (adj Z).unit.naturality g
  exact (congr($(h.symm).app (op W) z) :)

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_leftUnitor_hom_app_tensorSections.AlgebraicGeometry.Scheme.Modules.UnitorSections (ι)
lemma counit_app_shUnit (L : Y.Modules) (V : Y.Opens) (s : Γ(L, V)) :
    Scheme.Modules.Hom.app ((adj Y).counit.app L) V (shUnit ((ι Y).obj L) V s) = s := by
  have h := (adj Y).right_triangle_components L
  exact (congr($(h).app (op V) s) :)

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection_monoidalV2.AlgebraicGeometry.Scheme.Modules.PullbackTensorSections (presheafPullbackSection)
lemma e_hom_app_pullbackLocalSection (P : Y.PresheafOfModules) (V : Y.Opens) (s : P.obj (op V)) :
    Scheme.Modules.Hom.app ((e f).hom.app P) (f ⁻¹ᵁ V) (pullbackLocalSection f (shUnit P V s)) =
      shUnit ((pullback₀ f).obj P) (f ⁻¹ᵁ V) (presheafPullbackSection f P V s) :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection_monoidalV2.AlgebraicGeometry.Scheme.Modules.PullbackUnitSection.e_hom_app_pullbackLocalSection f P V s

lemma e_inv_app_shUnit (P : Y.PresheafOfModules) (V : Y.Opens) (s : P.obj (op V)) :
    Scheme.Modules.Hom.app ((e f).inv.app P) (f ⁻¹ᵁ V) (shUnit ((pullback₀ f).obj P) (f ⁻¹ᵁ V) (presheafPullbackSection f P V s)) =
      pullbackLocalSection f (shUnit P V s) :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection.AlgebraicGeometry.Scheme.Modules.PullbackTensorSections.e_inv_app_shUnit f P V s

lemma sheafify_δ_app_shUnit_tmul (A B : X.PresheafOfModules) (W : X.Opens) (a : A.obj (op W)) (b : B.obj (op W)) :
    (δ (Modules.sheafify X) A B).app W (shUnit (A ⊗ B) W (a ⊗ₜ[Γ(X, W)] b)) =
      Modules.tensorSections (L := (Modules.sheafify X).obj A) (M := (Modules.sheafify X).obj B)
        (shUnit A W a) (shUnit B W b) :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection_monoidalV2.AlgebraicGeometry.Scheme.Modules.PullbackTensorSections.sheafify_δ_app_shUnit_tmul A B W a b

def cmpIso (L M : Y.Modules) : (Modules.sheafify Y).obj ((ι Y).obj L ⊗ (ι Y).obj M) ≅ L ⊗ M :=
  (Functor.Monoidal.μIso (Modules.sheafify Y) ((ι Y).obj L) ((ι Y).obj M)).symm ≪≫
    ((asIso (adj Y).counit).app L ⊗ᵢ (asIso (adj Y).counit).app M)

lemma cmpIso_hom (L M : Y.Modules) :
    (cmpIso L M).hom = δ (Modules.sheafify Y) ((ι Y).obj L) ((ι Y).obj M) ≫
      ((adj Y).counit.app L ⊗ₘ (adj Y).counit.app M) := rfl

lemma tensorSections_eq (L M : Y.Modules) (V : Y.Opens) (s : Γ(L, V)) (t : Γ(M, V)) :
    Modules.tensorSections s t = Scheme.Modules.Hom.app (cmpIso L M).hom V
      (shUnit ((ι Y).obj L ⊗ (ι Y).obj M) V ((s : L.val.obj (op V)) ⊗ₜ[Γ(Y, V)] (t : M.val.obj (op V)))) := rfl

lemma pushforward_unit_app (V : Y.Opens) (g : (𝟙_ Y.PresheafOfModules).obj (op V)) :
    (ε (pf f)).app (op V) g = (f.app V (show Γ(Y, V) from g) :
      ((pf f).obj (𝟙_ X.PresheafOfModules)).obj (op V)) :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection.AlgebraicGeometry.Scheme.Modules.PullbackTensorSections.pushforward_unit_app f V g

lemma pb₀_η_app_presheafPullbackSection (V : Y.Opens) (g : (𝟙_ Y.PresheafOfModules).obj (op V)) :
    (η (pullback₀ f)).app (op (f ⁻¹ᵁ V)) (presheafPullbackSection f (𝟙_ Y.PresheafOfModules) V g)
      = (f.app V (show Γ(Y, V) from g) : (𝟙_ X.PresheafOfModules).obj (op (f ⁻¹ᵁ V))) :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection.AlgebraicGeometry.Scheme.Modules.PullbackTensorSections.pb₀_η_app_presheafPullbackSection f V g

lemma pb₀_ε_app (V : Y.Opens) (g : (𝟙_ Y.PresheafOfModules).obj (op V)) :
    (ε (pullback₀ f)).app (op (f ⁻¹ᵁ V)) (f.app V (show Γ(Y, V) from g) : (𝟙_ X.PresheafOfModules).obj (op (f ⁻¹ᵁ V)))
      = presheafPullbackSection f (𝟙_ Y.PresheafOfModules) V g :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection.AlgebraicGeometry.Scheme.Modules.PullbackTensorSections.pb₀_ε_app f V g

lemma sheafify_ε_app {Z : Scheme.{u}} (W : Z.Opens) (c : Γ(𝟙_ Z.Modules, W)) :
    Scheme.Modules.Hom.app (ε (Modules.sheafify Z)) W c = shUnit (𝟙_ Z.PresheafOfModules) W c :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection.AlgebraicGeometry.Scheme.Modules.PullbackTensorSections.sheafify_ε_app W c

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_pullbackLocalSection_monoidalV2.AlgebraicGeometry.Scheme.Modules (pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection)
theorem pullbackTensorUnitObjIso_hom_app_pullbackLocalSection' (V : Y.Opens) (g : Γ(𝟙_ Y.Modules, V)) :
    ((pullbackTensorUnitObjIso f).hom.app (f ⁻¹ᵁ V)) (pullbackLocalSection f g) =
      (show Γ(𝟙_ X.Modules, f ⁻¹ᵁ V) from f.app V (show Γ(Y, V) from g)) := by
  have hg : (show Γ(Y, V) from g) • Modules.unitSection V = g := by
    change (show Γ(Y, V) from g) * 1 = (show Γ(Y, V) from g)
    exact mul_one _
  have key : ((pullbackTensorUnitObjIso f).hom.app (f ⁻¹ᵁ V))
      (pullbackLocalSection f ((show Γ(Y, V) from g) • Modules.unitSection V)) =
        (show Γ(𝟙_ X.Modules, f ⁻¹ᵁ V) from f.app V (show Γ(Y, V) from g)) := by
    rw [pullbackLocalSection_smul, Scheme.Modules.Hom.app_smul,
      S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_pullbackLocalSection_monoidalV2.AlgebraicGeometry.Scheme.Modules.pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection]
    change f.app V (show Γ(Y, V) from g) * 1 = _
    rw [mul_one]
  rw [hg] at key
  exact key

end PullbackTensorSections

end AlgebraicGeometry.Scheme.Modules

open TopologicalSpace
p2m_open "AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isIso_pullback_map_projectionMorphism_iff.AlgebraicGeometry.Scheme.Modules"

namespace ModuleBaseChangeRestriction

variable {W X Y Z : Scheme.{u}}

theorem pullbackTensorUnitObjIso_hom_app_pullbackLocalSection (f : X ⟶ Y) (V : Y.Opens) (g : Γ(𝟙_ Y.Modules, V)) :
    ((pullbackTensorUnitObjIso f).hom.app (f ⁻¹ᵁ V)) (pullbackLocalSection f g)
      = (f.app V (g : Γ(Y, V)) : Γ(𝟙_ X.Modules, f ⁻¹ᵁ V)) :=
  AlgebraicGeometry.Scheme.Modules.PullbackTensorSections.pullbackTensorUnitObjIso_hom_app_pullbackLocalSection' f V g

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_zeroSchemeIdeal_tensorHom_monoidalV2.AlgebraicGeometry.Scheme.Modules (pullbackTensorObjIso_hom_app_pullbackLocalSection)
theorem projectionMorphism_app_tensorSections (i : Z ⟶ X) (F : X.Modules) (V : X.Opens)
    (a : Γ((Scheme.Modules.pushforward i).obj (𝟙_ Z.Modules), V)) (s : Γ(F, V)) :
    (projectionMorphism i F).app V (tensorSections a s)
      = (((show Γ(Z, i ⁻¹ᵁ V) from a) • pullbackLocalSection i s : Γ((Scheme.Modules.pullback i).obj F, i ⁻¹ᵁ V))
          : Γ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj F), V)) := by
  rw [projectionMorphism_def, Adjunction.homEquiv_unit]
  change (projectionMorphismMate i F).app (i ⁻¹ᵁ V) (pullbackLocalSection i (tensorSections a s)) = _
  rw [projectionMorphismMate_def]
  change (λ_ ((Scheme.Modules.pullback i).obj F)).hom.app _
      ((((Scheme.Modules.pullbackPushforwardAdjunction i).counit.app (𝟙_ Z.Modules)) ▷
          (Scheme.Modules.pullback i).obj F).app _
        ((Functor.Monoidal.μIso (Scheme.Modules.pullback i)
            ((Scheme.Modules.pushforward i).obj (𝟙_ Z.Modules)) F).inv.app _
          (pullbackLocalSection i (tensorSections a s)))) = _
  have hB1 : (Functor.Monoidal.μIso (Scheme.Modules.pullback i)
        ((Scheme.Modules.pushforward i).obj (𝟙_ Z.Modules)) F).inv.app (i ⁻¹ᵁ V)
        (pullbackLocalSection i (tensorSections a s))
      = tensorSections (pullbackLocalSection i a) (pullbackLocalSection i s) :=
    pullbackTensorObjIso_hom_app_pullbackLocalSection i a s
  rw [hB1, whiskerRight_app_tensorSections, counit_app_pullbackLocalSection, leftUnitor_hom_app_tensorSections]

theorem pullbackCongr_hom_app_app_pullbackLocalSection {f g : X ⟶ Y} (e : f = g) (L : Y.Modules) (V : Y.Opens)
    (s : Γ(L, V)) :
    (((pullbackCongr e).hom.app L).app (f ⁻¹ᵁ V)) (pullbackLocalSection f s)
      = ((Scheme.Modules.pullback g).obj L).presheaf.map (eqToHom (by rw [e])).op (pullbackLocalSection g s) := by
  subst e
  simp [pullbackCongr]

section main
variable (i : Z ⟶ X) (F : X.Modules) (U : X.Opens)

theorem sq : (i ⁻¹ᵁ U).ι ≫ i = (i ∣_ U) ≫ U.ι := (morphismRestrict_ι i U).symm

theorem preimage_eq (V : X.Opens) : (i ∣_ U) ⁻¹ᵁ U.ι ⁻¹ᵁ V = (i ⁻¹ᵁ U).ι ⁻¹ᵁ i ⁻¹ᵁ V := by
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, sq]

theorem isIso_baseChangeHom_restrict (N : Z.Modules) : IsIso (baseChangeHom (sq i U) N) :=
  isIso_baseChangeHom_of_isOpenImmersion (isPullback_morphismRestrict i U).flip N

theorem baseChangeHom_app_pullbackLocalSection (N : Z.Modules) (V : X.Opens)
    (t : Γ((Scheme.Modules.pushforward i).obj N, V)) :
    (baseChangeHom (sq i U) N).app (U.ι ⁻¹ᵁ V) (pullbackLocalSection U.ι t)
      = ((Scheme.Modules.pullback (i ⁻¹ᵁ U).ι).obj N).presheaf.map (eqToHom (preimage_eq i U V)).op
          (pullbackLocalSection (i ⁻¹ᵁ U).ι (t : Γ(N, i ⁻¹ᵁ V))) := by
  have h := unit_app_app_comp_baseChangeHom_app i U.ι (i ∣_ U) (i ⁻¹ᵁ U).ι (sq i U) N V
  exact CategoryTheory.ConcreteCategory.congr_hom h t

noncomputable def τIso :
    (Scheme.Modules.pullback (i ∣_ U)).obj ((Scheme.Modules.pullback U.ι).obj F) ≅
      (Scheme.Modules.pullback (i ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback i).obj F) :=
  (pullbackComp (i ∣_ U) U.ι).app F ≪≫ (pullbackCongr (sq i U).symm).app F ≪≫
    ((pullbackComp (i ⁻¹ᵁ U).ι i).app F).symm

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover.AlgebraicGeometry.Scheme.Modules.ObjGlue (app_presheaf_map)
theorem τIso_hom_app_pullbackLocalSection (V : X.Opens) (s : Γ(F, V)) :
    (τIso i F U).hom.app _ (pullbackLocalSection (i ∣_ U) (pullbackLocalSection U.ι s))
      = ((Scheme.Modules.pullback (i ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback i).obj F)).presheaf.map
          (eqToHom (preimage_eq i U V)).op (pullbackLocalSection (i ⁻¹ᵁ U).ι (pullbackLocalSection i s)) := by
  have h1 := pullbackComp_hom_app_pullbackLocalSection (i ∣_ U) U.ι F V s
  have h2 := pullbackCongr_hom_app_app_pullbackLocalSection (sq i U).symm F V s
  have h3 := pullbackComp_hom_app_pullbackLocalSection (i ⁻¹ᵁ U).ι i F V s

  have hid := CategoryTheory.ConcreteCategory.congr_hom
    (congrArg (fun k => Scheme.Modules.Hom.app k ((i ⁻¹ᵁ U).ι ⁻¹ᵁ i ⁻¹ᵁ V))
      ((pullbackComp (i ⁻¹ᵁ U).ι i).hom_inv_id_app F))
    (pullbackLocalSection (i ⁻¹ᵁ U).ι (pullbackLocalSection i s))
  have h3' : ((pullbackComp (i ⁻¹ᵁ U).ι i).inv.app F).app ((i ⁻¹ᵁ U).ι ⁻¹ᵁ i ⁻¹ᵁ V)
      (pullbackLocalSection ((i ⁻¹ᵁ U).ι ≫ i) s) = pullbackLocalSection (i ⁻¹ᵁ U).ι (pullbackLocalSection i s) := by
    rw [← h3]
    exact hid

  change ((pullbackComp (i ⁻¹ᵁ U).ι i).inv.app F).app _
      (((pullbackCongr (sq i U).symm).hom.app F).app _
        (((pullbackComp (i ∣_ U) U.ι).hom.app F).app _ (pullbackLocalSection (i ∣_ U) (pullbackLocalSection U.ι s)))) = _
  rw [h1]
  erw [h2, app_presheaf_map, h3']
  all_goals rfl

noncomputable def βIso :
    (Scheme.Modules.pullback U.ι).obj ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj F)) ≅
      (Scheme.Modules.pushforward (i ∣_ U)).obj
        ((Scheme.Modules.pullback (i ∣_ U)).obj ((Scheme.Modules.pullback U.ι).obj F)) :=
  haveI := isIso_baseChangeHom_restrict i U ((Scheme.Modules.pullback i).obj F)
  asIso (baseChangeHom (sq i U) ((Scheme.Modules.pullback i).obj F)) ≪≫
    (Scheme.Modules.pushforward (i ∣_ U)).mapIso (τIso i F U).symm

noncomputable def unitBC :
    (Scheme.Modules.pullback U.ι).obj ((Scheme.Modules.pushforward i).obj (𝟙_ Z.Modules)) ≅
      (Scheme.Modules.pushforward (i ∣_ U)).obj (𝟙_ _) :=
  haveI := isIso_baseChangeHom_restrict i U (𝟙_ Z.Modules)
  asIso (baseChangeHom (sq i U) (𝟙_ Z.Modules)) ≪≫
    (Scheme.Modules.pushforward (i ∣_ U)).mapIso (pullbackTensorUnitObjIso (i ⁻¹ᵁ U).ι)

noncomputable def αIso :
    (Scheme.Modules.pullback U.ι).obj ((Scheme.Modules.pushforward i).obj (𝟙_ Z.Modules) ⊗ F) ≅
      (Scheme.Modules.pushforward (i ∣_ U)).obj (𝟙_ _) ⊗ (Scheme.Modules.pullback U.ι).obj F :=
  pullbackTensorObjIso U.ι _ F ≪≫ whiskerRightIso (unitBC i U) _

noncomputable def nf (V : X.Opens) (a : Γ((Scheme.Modules.pushforward i).obj (𝟙_ Z.Modules), V)) (s : Γ(F, V)) :
    Γ((Scheme.Modules.pullback (i ∣_ U)).obj ((Scheme.Modules.pullback U.ι).obj F), (i ∣_ U) ⁻¹ᵁ U.ι ⁻¹ᵁ V) :=
  (show Γ(↑(i ⁻¹ᵁ U), (i ∣_ U) ⁻¹ᵁ U.ι ⁻¹ᵁ V) from
      (i ⁻¹ᵁ U).toScheme.presheaf.map (eqToHom (preimage_eq i U V)).op
        ((i ⁻¹ᵁ U).ι.app (i ⁻¹ᵁ V) (show Γ(Z, i ⁻¹ᵁ V) from a))) •
    pullbackLocalSection (i ∣_ U) (pullbackLocalSection U.ι s)

theorem key_lhs (V : X.Opens) (a : Γ((Scheme.Modules.pushforward i).obj (𝟙_ Z.Modules), V)) (s : Γ(F, V)) :
    ((Scheme.Modules.pullback U.ι).map (projectionMorphism i F) ≫ (βIso i F U).hom).app (U.ι ⁻¹ᵁ V)
        (pullbackLocalSection U.ι (tensorSections a s))
      = (nf i F U V a s : Γ((Scheme.Modules.pushforward (i ∣_ U)).obj
          ((Scheme.Modules.pullback (i ∣_ U)).obj ((Scheme.Modules.pullback U.ι).obj F)), U.ι ⁻¹ᵁ V)) := by
  have := isIso_baseChangeHom_restrict i U ((Scheme.Modules.pullback i).obj F)

  change (τIso i F U).inv.app _ ((baseChangeHom (sq i U) ((Scheme.Modules.pullback i).obj F)).app _
    (((Scheme.Modules.pullback U.ι).map (projectionMorphism i F)).app _ (pullbackLocalSection U.ι (tensorSections a s)))) = _
  rw [← pullbackLocalSection_app, projectionMorphism_app_tensorSections]
  erw [baseChangeHom_app_pullbackLocalSection i U ((Scheme.Modules.pullback i).obj F) V]
  rw [pullbackLocalSection_smul, Scheme.Modules.map_smul, Scheme.Modules.Hom.app_smul]

  have hτ := τIso_hom_app_pullbackLocalSection i F U V s
  have hid := CategoryTheory.ConcreteCategory.congr_hom
    (congrArg (fun k => Scheme.Modules.Hom.app k ((i ∣_ U) ⁻¹ᵁ U.ι ⁻¹ᵁ V)) ((τIso i F U).hom_inv_id))
    (pullbackLocalSection (i ∣_ U) (pullbackLocalSection U.ι s))
  have hinv : (τIso i F U).inv.app _
      (((Scheme.Modules.pullback (i ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback i).obj F)).presheaf.map
          (eqToHom (preimage_eq i U V)).op (pullbackLocalSection (i ⁻¹ᵁ U).ι (pullbackLocalSection i s)))
      = pullbackLocalSection (i ∣_ U) (pullbackLocalSection U.ι s) := by
    rw [← hτ]
    exact hid
  erw [hinv]
  all_goals rfl

theorem key_rhs (V : X.Opens) (a : Γ((Scheme.Modules.pushforward i).obj (𝟙_ Z.Modules), V)) (s : Γ(F, V)) :
    ((αIso i F U).hom ≫ projectionMorphism (i ∣_ U) ((Scheme.Modules.pullback U.ι).obj F)).app (U.ι ⁻¹ᵁ V)
        (pullbackLocalSection U.ι (tensorSections a s))
      = (nf i F U V a s : Γ((Scheme.Modules.pushforward (i ∣_ U)).obj
          ((Scheme.Modules.pullback (i ∣_ U)).obj ((Scheme.Modules.pullback U.ι).obj F)), U.ι ⁻¹ᵁ V)) := by
  have := isIso_baseChangeHom_restrict i U (𝟙_ Z.Modules)
  change (projectionMorphism (i ∣_ U) ((Scheme.Modules.pullback U.ι).obj F)).app _
    (((unitBC i U).hom ▷ (Scheme.Modules.pullback U.ι).obj F).app _
      ((pullbackTensorObjIso U.ι ((Scheme.Modules.pushforward i).obj (𝟙_ Z.Modules)) F).hom.app _
        (pullbackLocalSection U.ι (tensorSections a s)))) = _
  rw [pullbackTensorObjIso_hom_app_pullbackLocalSection _, whiskerRight_app_tensorSections]

  have hu : (unitBC i U).hom.app (U.ι ⁻¹ᵁ V) (pullbackLocalSection U.ι a)
      = (show Γ((Scheme.Modules.pushforward (i ∣_ U)).obj (𝟙_ _), U.ι ⁻¹ᵁ V) from
          (𝟙_ (↑(i ⁻¹ᵁ U) : Scheme.{u}).Modules).presheaf.map (eqToHom (preimage_eq i U V)).op
            ((show Γ(𝟙_ (↑(i ⁻¹ᵁ U) : Scheme.{u}).Modules, (i ⁻¹ᵁ U).ι ⁻¹ᵁ i ⁻¹ᵁ V) from
              (i ⁻¹ᵁ U).ι.app (i ⁻¹ᵁ V) (show Γ(Z, i ⁻¹ᵁ V) from a)))) := by
    change (pullbackTensorUnitObjIso (i ⁻¹ᵁ U).ι).hom.app _
      ((baseChangeHom (sq i U) (𝟙_ Z.Modules)).app _ (pullbackLocalSection U.ι a)) = _
    erw [baseChangeHom_app_pullbackLocalSection i U (𝟙_ Z.Modules) V a]
    rw [app_presheaf_map]
    erw [pullbackTensorUnitObjIso_hom_app_pullbackLocalSection]
  rw [hu]
  erw [projectionMorphism_app_tensorSections]
  all_goals rfl

theorem key :
    (Scheme.Modules.pullback U.ι).map (projectionMorphism i F) ≫ (βIso i F U).hom
      = (αIso i F U).hom ≫ projectionMorphism (i ∣_ U) ((Scheme.Modules.pullback U.ι).obj F) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).homEquiv _ _).injective
  apply tensor_hom_ext
  intro V a s
  have e1 := app_pullbackLocalSection U.ι
    ((Scheme.Modules.pullback U.ι).map (projectionMorphism i F) ≫ (βIso i F U).hom) (tensorSections a s)
  have e2 := app_pullbackLocalSection U.ι
    ((αIso i F U).hom ≫ projectionMorphism (i ∣_ U) ((Scheme.Modules.pullback U.ι).obj F)) (tensorSections a s)
  rw [key_lhs] at e1
  rw [key_rhs] at e2
  exact e1.symm.trans e2

theorem main :
    IsIso ((Scheme.Modules.pullback U.ι).map (projectionMorphism i F)) ↔
      IsIso (projectionMorphism (i ∣_ U) ((Scheme.Modules.pullback U.ι).obj F)) := by
  have hk := key i F U
  constructor
  · intro h
    have e : projectionMorphism (i ∣_ U) ((Scheme.Modules.pullback U.ι).obj F)
        = (αIso i F U).inv ≫ ((Scheme.Modules.pullback U.ι).map (projectionMorphism i F) ≫ (βIso i F U).hom) := by
      rw [hk, Iso.inv_hom_id_assoc]
    have h1 : IsIso ((Scheme.Modules.pullback U.ι).map (projectionMorphism i F) ≫ (βIso i F U).hom) :=
      @IsIso.comp_isIso _ _ _ _ _ _ _ h (Iso.isIso_hom _)
    rw [e]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_inv _) h1
  · intro h
    have e : (Scheme.Modules.pullback U.ι).map (projectionMorphism i F)
        = ((αIso i F U).hom ≫ projectionMorphism (i ∣_ U) ((Scheme.Modules.pullback U.ι).obj F)) ≫
            (βIso i F U).inv := by
      rw [← hk, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have h1 : IsIso ((αIso i F U).hom ≫ projectionMorphism (i ∣_ U) ((Scheme.Modules.pullback U.ι).obj F)) :=
      @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) h
    rw [e]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (Iso.isIso_inv _)

end main

end ModuleBaseChangeRestriction

theorem _root_.AlgebraicGeometry.Scheme.Modules.isIso_pullback_map_projectionMorphism_iff {Z X : Scheme.{u}} (i : Z ⟶ X) (F : X.Modules) (U : X.Opens) :
    IsIso ((Scheme.Modules.pullback U.ι).map (Scheme.Modules.projectionMorphism i F)) ↔
      IsIso (Scheme.Modules.projectionMorphism (i ∣_ U) ((Scheme.Modules.pullback U.ι).obj F)) :=
  ModuleBaseChangeRestriction.main i F U

end
end S_AlgebraicGeometry_Scheme_Modules_isIso_pullback_map_projectionMorphism_iff
end FermatProofs
end

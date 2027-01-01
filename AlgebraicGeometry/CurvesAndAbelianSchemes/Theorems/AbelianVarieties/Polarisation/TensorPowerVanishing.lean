import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianTranslationMul
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.SymmetricTensorPowerVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.SymmetricTwist
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullFibreDimension
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_phi_tensor_iso_phi_of_inPicZero


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (𝓛 M : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (hM : InPicZero f L M) (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    Nonempty (
      (Scheme.Modules.pullback (L.translate x)).obj (𝓛 ⊗ M) ⊗ Scheme.Modules.dual (𝓛 ⊗ M) ≅
      (Scheme.Modules.pullback (L.translate x)).obj 𝓛 ⊗ Scheme.Modules.dual 𝓛) := by
  classical
  let Tx := L.translate x
  let X : A.Modules := (Scheme.Modules.pullback Tx).obj 𝓛
  let N : A.Modules := 𝓛 ⊗ M
  have hN : Scheme.Modules.IsInvertible N := Scheme.Modules.IsInvertible.tensor_monoidalV2 h𝓛 hM.1
  obtain ⟨U⟩ := (Scheme.Modules.IsInvertible.dual_monoidalV2 h𝓛).2
  obtain ⟨W⟩ := (Scheme.Modules.IsInvertible.dual_monoidalV2 hN).2
  obtain ⟨E⟩ := hM.2 x

  let J : Scheme.Modules.dual 𝓛 ≅ M ⊗ Scheme.Modules.dual N :=
    (ρ_ (Scheme.Modules.dual 𝓛)).symm ≪≫ (Iso.refl _ ⊗ᵢ W.symm) ≪≫
      (α_ (Scheme.Modules.dual 𝓛) N (Scheme.Modules.dual N)).symm ≪≫
      ((α_ (Scheme.Modules.dual 𝓛) 𝓛 M).symm ⊗ᵢ Iso.refl _) ≪≫
      (((β_ (Scheme.Modules.dual 𝓛) 𝓛 ≪≫ U) ⊗ᵢ Iso.refl M) ⊗ᵢ Iso.refl _) ≪≫
      ((λ_ M) ⊗ᵢ Iso.refl _)
  exact ⟨(Scheme.Modules.pullbackTensorObjIso Tx 𝓛 M ⊗ᵢ Iso.refl _) ≪≫ ((Iso.refl X ⊗ᵢ E) ⊗ᵢ Iso.refl _) ≪≫
    (α_ X M (Scheme.Modules.dual N)) ≪≫ (Iso.refl X ⊗ᵢ J.symm)⟩
end S_AlgebraicGeometry_Polarisation_nonempty_phi_tensor_iso_phi_of_inPicZero
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.nonempty_phi_tensor_iso_phi_of_inPicZero
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (𝓛 M : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (hM : InPicZero f L M) (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    Nonempty (
      (Scheme.Modules.pullback (L.translate x)).obj (𝓛 ⊗ M) ⊗ Scheme.Modules.dual (𝓛 ⊗ M) ≅
      (Scheme.Modules.pullback (L.translate x)).obj 𝓛 ⊗ Scheme.Modules.dual 𝓛) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_phi_tensor_iso_phi_of_inPicZero.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_kernelPts_tensor_eq_of_inPicZero


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace KernelPointsPicZeroTwist

variable {X : Scheme.{0}}

theorem tensor_dual_iso_unit_of_iso {N P : X.Modules} (hP : Scheme.Modules.IsInvertible P)
    (h : Nonempty (N ≅ P)) : Nonempty (N ⊗ Scheme.Modules.dual P ≅ 𝟙_ X.Modules) := by
  obtain ⟨e⟩ := h
  obtain ⟨ε⟩ := (Scheme.Modules.IsInvertible.dual_monoidalV2 hP).2
  exact ⟨(e ⊗ᵢ Iso.refl _) ≪≫ ε⟩

theorem iso_of_tensor_dual_iso_unit {N P : X.Modules} (hP : Scheme.Modules.IsInvertible P)
    (h : Nonempty (N ⊗ Scheme.Modules.dual P ≅ 𝟙_ X.Modules)) : Nonempty (N ≅ P) := by
  obtain ⟨e⟩ := h
  obtain ⟨ε⟩ := (Scheme.Modules.IsInvertible.dual_monoidalV2 hP).2
  exact CategoryTheory.MonoidalCategory.nonempty_iso_of_tensor_iso_tensorUnit
    (Iso.refl (Scheme.Modules.dual P)) ⟨(β_ _ _) ≪≫ e⟩ ⟨(β_ _ _) ≪≫ ε⟩

end KernelPointsPicZeroTwist

open KernelPointsPicZeroTwist in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜)
    (Q : A.Modules) (hQ : InPicZero f L Q) :
    kernelPts f L (𝓜 ⊗ Q) = kernelPts f L 𝓜 := by
  ext x
  rw [AlgebraicGeometry.Polarisation.mem_kernelPts_iff_nonempty_pullback_translate_iso,
    AlgebraicGeometry.Polarisation.mem_kernelPts_iff_nonempty_pullback_translate_iso]
  have hMQ : Scheme.Modules.IsInvertible (𝓜 ⊗ Q) :=
    AlgebraicGeometry.Scheme.Modules.IsInvertible.tensor_monoidalV2 h𝓜 hQ.1
  obtain ⟨Φ⟩ := AlgebraicGeometry.Polarisation.nonempty_phi_tensor_iso_phi_of_inPicZero k f L 𝓜 Q h𝓜 hQ x
  constructor
  · intro h
    obtain ⟨u⟩ := tensor_dual_iso_unit_of_iso hMQ h
    exact iso_of_tensor_dual_iso_unit h𝓜 ⟨Φ.symm ≪≫ u⟩
  · intro h
    obtain ⟨u⟩ := tensor_dual_iso_unit_of_iso h𝓜 h
    exact iso_of_tensor_dual_iso_unit hMQ ⟨Φ ≪≫ u⟩
end S_AlgebraicGeometry_Polarisation_kernelPts_tensor_eq_of_inPicZero
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.kernelPts_tensor_eq_of_inPicZero
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜)
    (Q : A.Modules) (hQ : InPicZero f L Q) :
    kernelPts f L (𝓜 ⊗ Q) = kernelPts f L 𝓜 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_kernelPts_tensor_eq_of_inPicZero.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_finrank_sections_eq_of_iso_pullback_translate


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

open Opposite in
theorem solution
    (k : Type) [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (𝓜 : A.Modules) (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (𝓝 : A.Modules) (e : 𝓝 ≅ (Scheme.Modules.pullback (L.translate x)).obj 𝓜) :
    letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
    letI : Module k Γ(𝓜, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
    letI : Module k Γ(𝓝, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
    Module.finrank k Γ(𝓝, ⊤) = Module.finrank k Γ(𝓜, ⊤) := by
  classical
  let alg : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
  let modM : Module k Γ(𝓜, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
  let modN : Module k Γ(𝓝, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
  show Module.finrank k Γ(𝓝, ⊤) = Module.finrank k Γ(𝓜, ⊤)
  have halg : ∀ c : k, algebraMap k Γ(A, ⊤) c = f.appLE ⊤ ⊤ le_top ((Scheme.ΓSpecIso (.of k)).inv c) := fun _ => rfl

  set Φ : A ⟶ A := L.translate x with hΦ
  have hΦf : Φ ≫ f = f := L.translate_over x
  have h1 : Φ ≫ L.translate (L.inv _ x) = 𝟙 A := by
    rw [hΦ, ← RelativeGroupLaw.translate_mul, L.mul_inv_cancel, RelativeGroupLaw.translate_one]
  have h2 : L.translate (L.inv _ x) ≫ Φ = 𝟙 A := by
    rw [hΦ, ← RelativeGroupLaw.translate_mul, L.inv_mul_cancel, RelativeGroupLaw.translate_one]
  have : IsIso Φ := ⟨⟨L.translate (L.inv _ x), h1, h2⟩⟩

  have hge : (⊤ : A.Opens) ≤ Φ ''ᵁ ⊤ := by
    intro y _
    obtain ⟨z, hz⟩ := Φ.surjective y
    exact ⟨z, trivial, hz⟩
  have hle : Φ ''ᵁ (⊤ : A.Opens) ≤ ⊤ := le_top

  let e' : 𝓝 ≅ (Scheme.Modules.restrictFunctor Φ).obj 𝓜 := e ≪≫ ((Scheme.Modules.restrictFunctorIsoPullback Φ).app 𝓜).symm

  have hkey : ∀ c : k, A.presheaf.map (homOfLE hge).op ((Φ.appIso ⊤).inv (algebraMap k Γ(A, ⊤) c)) =
      algebraMap k Γ(A, ⊤) c := by
    intro c
    rw [halg]
    have hcomp : f.appLE ⊤ ⊤ le_top = f.appLE ⊤ ⊤ le_top ≫ Φ.appLE ⊤ ⊤ le_top := by
      rw [Scheme.Hom.appLE_comp_appLE]
      have : ∀ (g : A ⟶ Spec (CommRingCat.of k)) (hg : g = f) (h₁ : (⊤ : A.Opens) ≤ g ⁻¹ᵁ ⊤) (h₂ : (⊤ : A.Opens) ≤ f ⁻¹ᵁ ⊤),
          g.appLE ⊤ ⊤ h₁ = f.appLE ⊤ ⊤ h₂ := by
        rintro g rfl h₁ h₂; rfl
      exact (this (Φ ≫ f) hΦf _ _).symm
    show ((f.appLE ⊤ ⊤ le_top) ≫ (Φ.appIso ⊤).inv ≫ A.presheaf.map (homOfLE hge).op) ((Scheme.ΓSpecIso (.of k)).inv c) =
      f.appLE ⊤ ⊤ le_top ((Scheme.ΓSpecIso (.of k)).inv c)
    conv_lhs => rw [hcomp]
    rw [Category.assoc, Scheme.Hom.appLE_appIso_inv_assoc]
    rw [show A.presheaf.map (homOfLE hle).op ≫ A.presheaf.map (homOfLE hge).op = 𝟙 _ from by
        rw [← Functor.map_comp, ← op_comp, show homOfLE hge ≫ homOfLE hle = 𝟙 _ from Subsingleton.elim _ _, op_id,
          CategoryTheory.Functor.map_id],
      Category.comp_id]

  have hM1 : ∀ y : Γ(𝓜, Φ ''ᵁ ⊤), 𝓜.presheaf.map (homOfLE hle).op (𝓜.presheaf.map (homOfLE hge).op y) = y := by
    intro y
    rw [← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp,
      show homOfLE hle ≫ homOfLE hge = 𝟙 _ from Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id]
    rfl
  have hM2 : ∀ m : Γ(𝓜, ⊤), 𝓜.presheaf.map (homOfLE hge).op (𝓜.presheaf.map (homOfLE hle).op m) = m := by
    intro m
    rw [← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp,
      show homOfLE hge ≫ homOfLE hle = 𝟙 _ from Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id]
    rfl
  have he1 : ∀ n : Γ(𝓝, ⊤), e'.inv.app ⊤ (e'.hom.app ⊤ n) = n := by
    intro n
    rw [← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id, Scheme.Modules.Hom.id_app]
    rfl
  have he2 : ∀ y : Γ((Scheme.Modules.restrictFunctor Φ).obj 𝓜, ⊤), e'.hom.app ⊤ (e'.inv.app ⊤ y) = y := by
    intro y
    rw [← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id, Scheme.Modules.Hom.id_app]
    rfl

  have hstep : ∀ (r : Γ(A, ⊤)) (y : Γ((Scheme.Modules.restrictFunctor Φ).obj 𝓜, ⊤)),
      𝓜.presheaf.map (homOfLE hge).op (r • y) =
        A.presheaf.map (homOfLE hge).op ((Φ.appIso ⊤).inv r) • 𝓜.presheaf.map (homOfLE hge).op y :=
    fun r y => Scheme.Modules.map_smul 𝓜 (homOfLE hge) ((Φ.appIso ⊤).inv r) y

  let E : Γ(𝓝, ⊤) ≃ₗ[k] Γ(𝓜, ⊤) :=
    { toFun := fun n => 𝓜.presheaf.map (homOfLE hge).op (e'.hom.app ⊤ n : Γ(𝓜, Φ ''ᵁ ⊤))
      invFun := fun m => e'.inv.app ⊤ (𝓜.presheaf.map (homOfLE hle).op m)
      map_add' := fun a b => by
        show 𝓜.presheaf.map (homOfLE hge).op (e'.hom.app ⊤ (a + b) : Γ(𝓜, Φ ''ᵁ ⊤)) = _
        rw [map_add]
        exact map_add (ConcreteCategory.hom (𝓜.presheaf.map (homOfLE hge).op)) _ _
      map_smul' := fun c n => by
        show 𝓜.presheaf.map (homOfLE hge).op (e'.hom.app ⊤ (algebraMap k Γ(A, ⊤) c • n) : Γ(𝓜, Φ ''ᵁ ⊤)) =
          algebraMap k Γ(A, ⊤) c • 𝓜.presheaf.map (homOfLE hge).op (e'.hom.app ⊤ n : Γ(𝓜, Φ ''ᵁ ⊤))
        rw [Scheme.Modules.Hom.app_smul, hstep, hkey]
      left_inv := fun n => by
        show e'.inv.app ⊤ (𝓜.presheaf.map (homOfLE hle).op (𝓜.presheaf.map (homOfLE hge).op (e'.hom.app ⊤ n))) = n
        rw [hM1, he1]
      right_inv := fun m => by
        show 𝓜.presheaf.map (homOfLE hge).op (e'.hom.app ⊤ (e'.inv.app ⊤ (𝓜.presheaf.map (homOfLE hle).op m))) = m
        rw [he2, hM2] }
  exact LinearEquiv.finrank_eq E
end S_AlgebraicGeometry_Polarisation_finrank_sections_eq_of_iso_pullback_translate
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.finrank_sections_eq_of_iso_pullback_translate
    (k : Type) [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (𝓜 : A.Modules) (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (𝓝 : A.Modules) (e : 𝓝 ≅ (Scheme.Modules.pullback (L.translate x)).obj 𝓜) :
    letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
    letI : Module k Γ(𝓜, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
    letI : Module k Γ(𝓝, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
    Module.finrank k Γ(𝓝, ⊤) = Module.finrank k Γ(𝓜, ⊤) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_finrank_sections_eq_of_iso_pullback_translate.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_subsingleton_HSucc_of_forall_subsingleton_HSucc_pullback_translate


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (h : ∀ (𝒰 : A.OrderedAffineCover) (i : ℕ),
      Subsingleton ((OModulePresheaf.ofModules f ((Scheme.Modules.pullback (L.translate x)).obj 𝓜)).HSucc 𝒰 i))
    (𝒰 : A.OrderedAffineCover) (i : ℕ) :
    Subsingleton ((OModulePresheaf.ofModules f 𝓜).HSucc 𝒰 i) := by
  classical
  have : IsProper f := hA.proper

  have hT : L.translate x ≫ f = f := L.translate_over x
  have : IsIso (L.translate x) := by
    refine ⟨⟨L.translate (L.inv (𝟙 _) x), ?_, ?_⟩⟩
    · rw [← L.translate_mul, L.mul_inv_cancel, L.translate_one]
    · rw [← L.translate_mul, L.inv_mul_cancel, L.translate_one]

  have hfin : (OModulePresheaf.ofModules f 𝓜).CechFinite 𝒰 :=
    AlgebraicGeometry.OModulePresheaf.cechFinite_ofModules_of_locallyTrivial f 𝓜 h𝓜.exists_trivialization 𝒰
  have hfin' : (OModulePresheaf.ofModules f ((Scheme.Modules.pullback (L.translate x)).obj 𝓜)).CechFinite 𝒰 :=
    AlgebraicGeometry.OModulePresheaf.cechFinite_ofModules_of_locallyTrivial f _ (h𝓜.pullback _).exists_trivialization 𝒰
  have : Module.Finite k ((OModulePresheaf.ofModules f 𝓜).HSucc 𝒰 i) := hfin.2 i
  have : Module.Finite k ((OModulePresheaf.ofModules f ((Scheme.Modules.pullback (L.translate x)).obj 𝓜)).HSucc 𝒰 i) :=
    hfin'.2 i

  have hrk := AlgebraicGeometry.OModulePresheaf.cechFinrank_ofModules_pullback_eq_of_isIso f (L.translate x) 𝓜 h𝓜 𝒰 𝒰 (i + 1)
  have htransport : ∀ (g : A ⟶ Spec (CommRingCat.of k)) (hg : g = f) (N : A.Modules),
      (OModulePresheaf.ofModules g N).cechFinrank 𝒰 (i + 1) = (OModulePresheaf.ofModules f N).cechFinrank 𝒰 (i + 1) := by
    rintro g rfl N; rfl
  rw [htransport _ hT, OModulePresheaf.cechFinrank_succ, OModulePresheaf.cechFinrank_succ] at hrk
  have h0 : Module.finrank k ((OModulePresheaf.ofModules f ((Scheme.Modules.pullback (L.translate x)).obj 𝓜)).HSucc 𝒰 i) = 0 :=
    haveI := h 𝒰 i; Module.finrank_zero_of_subsingleton
  rw [h0] at hrk
  exact Module.finrank_zero_iff.mp hrk.symm
end S_AlgebraicGeometry_Polarisation_subsingleton_HSucc_of_forall_subsingleton_HSucc_pullback_translate
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.subsingleton_HSucc_of_forall_subsingleton_HSucc_pullback_translate
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (h : ∀ (𝒰 : A.OrderedAffineCover) (i : ℕ),
      Subsingleton ((OModulePresheaf.ofModules f ((Scheme.Modules.pullback (L.translate x)).obj 𝓜)).HSucc 𝒰 i))
    (𝒰 : A.OrderedAffineCover) (i : ℕ) :
    Subsingleton ((OModulePresheaf.ofModules f 𝓜).HSucc 𝒰 i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_subsingleton_HSucc_of_forall_subsingleton_HSucc_pullback_translate.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_subsingleton_HSucc_of_iso_tensorPow_of_finite_kernelPts_of_finrank_pos


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace VanishGenReduce

noncomputable def tensorPowIso {X : Scheme.{0}} {M M' : X.Modules} (e : M ≅ M') : ∀ n : ℕ, M.tensorPow n ≅ M'.tensorPow n
  | 0 => Iso.refl _
  | n + 1 => tensorPowIso e n ⊗ᵢ e

theorem isInvertible_of_iso {X : Scheme.{0}} {M M' : X.Modules} (e : M ≅ M') (h : Scheme.Modules.IsInvertible M') :
    Scheme.Modules.IsInvertible M := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hx, ⟨eU⟩⟩ := h.exists_trivialization x
  exact ⟨U, hx, ⟨(Scheme.Modules.pullback U.ι).mapIso e ≪≫ eU⟩⟩

end VanishGenReduce

open VanishGenReduce in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (hK : (kernelPts f L 𝓜).Finite)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓜, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓜, ⊤))
    (n : ℕ) (hn : 0 < n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓜.tensorPow n)
    (𝒰 : A.OrderedAffineCover) (i : ℕ) :
    Subsingleton ((OModulePresheaf.ofModules f 𝓝).HSucc 𝒰 i) := by
  classical

  have : Smooth f := hA.smooth
  obtain ⟨g, hg⟩ := GoodReductionJacobian.RelativeGroupLaw.exists_smoothOfRelativeDimension_of_smooth L
  have := hg
  have hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g := by
    intro s
    refine AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq f g s ?_
    refine ⟨(L.one (𝟙 (Spec (CommRingCat.of k)))).1.base s, ?_⟩
    have h1 : ((L.one (𝟙 (Spec (CommRingCat.of k)))).1 ≫ f).base s = s := by
      rw [(L.one (𝟙 (Spec (CommRingCat.of k)))).2]; simp
    simpa using h1

  obtain ⟨Q, hQ, hsym⟩ :=
    AlgebraicGeometry.Polarisation.exists_inPicZero_isSymmetric_tensor_of_kernelPts_finite k f L hc hA g hdim 𝓜 h𝓜 hK
  obtain ⟨x, ⟨ex⟩⟩ :=
    AlgebraicGeometry.Polarisation.exists_nonempty_tensor_iso_pullback_translate_of_inPicZero_of_kernelPts_finite
      k f L hc hA 𝓜 h𝓜 hK Q hQ

  have h𝓢 : Scheme.Modules.IsInvertible (𝓜 ⊗ Q) := h𝓜.tensor_monoidalV2 hQ.1
  have hK𝓢 : (kernelPts f L (𝓜 ⊗ Q)).Finite := by
    rw [AlgebraicGeometry.Polarisation.kernelPts_tensor_eq_of_inPicZero k f L 𝓜 h𝓜 Q hQ]; exact hK
  have e1 : (𝓜 ⊗ Q).tensorPow 1 ≅ (Scheme.Modules.pullback (L.translate x)).obj 𝓜 :=
    Scheme.Modules.tensorPowOneIso (𝓜 ⊗ Q) ≪≫ β_ 𝓜 Q ≪≫ ex
  have hpos𝓢 : ∃ m : ℕ, 0 < m ∧
      letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ((𝓜 ⊗ Q).tensorPow m, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ((𝓜 ⊗ Q).tensorPow m, ⊤) := by
    refine ⟨1, Nat.one_pos, ?_⟩
    have h1 := AlgebraicGeometry.Polarisation.finrank_sections_eq_of_iso_pullback_translate k f L 𝓜 x ((𝓜 ⊗ Q).tensorPow 1) e1
    rw [h1]
    exact hpos

  obtain ⟨epow⟩ := AlgebraicGeometry.Scheme.Modules.nonempty_pullback_tensorPow_iso_monoidalV2 (L.translate x) 𝓜 n
  have eN : (Scheme.Modules.pullback (L.translate x)).obj 𝓝 ≅ (𝓜 ⊗ Q).tensorPow n :=
    (Scheme.Modules.pullback (L.translate x)).mapIso e ≪≫ epow ≪≫ tensorPowIso (ex.symm ≪≫ (β_ 𝓜 Q).symm) n
  have hT : ∀ (𝒰' : A.OrderedAffineCover) (j : ℕ),
      Subsingleton ((OModulePresheaf.ofModules f ((Scheme.Modules.pullback (L.translate x)).obj 𝓝)).HSucc 𝒰' j) :=
    fun 𝒰' j =>
      AlgebraicGeometry.Polarisation.subsingleton_HSucc_of_iso_tensorPow_of_isSymmetric_of_finite_kernelPts_of_exists_finrank_tensorPow_pos
        k f L hc hA (𝓜 ⊗ Q) h𝓢 hsym hK𝓢 hpos𝓢 n hn ((Scheme.Modules.pullback (L.translate x)).obj 𝓝) eN 𝒰' j
  have h𝓝 : Scheme.Modules.IsInvertible 𝓝 := isInvertible_of_iso e (h𝓜.tensorPow_monoidalV2 n)
  exact AlgebraicGeometry.Polarisation.subsingleton_HSucc_of_forall_subsingleton_HSucc_pullback_translate
    k f L hc hA 𝓝 h𝓝 x hT 𝒰 i
end S_AlgebraicGeometry_Polarisation_subsingleton_HSucc_of_iso_tensorPow_of_finite_kernelPts_of_finrank_pos
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.subsingleton_HSucc_of_iso_tensorPow_of_finite_kernelPts_of_finrank_pos
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (hK : (kernelPts f L 𝓜).Finite)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓜, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓜, ⊤))
    (n : ℕ) (hn : 0 < n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓜.tensorPow n)
    (𝒰 : A.OrderedAffineCover) (i : ℕ) :
    Subsingleton ((OModulePresheaf.ofModules f 𝓝).HSucc 𝒰 i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_subsingleton_HSucc_of_iso_tensorPow_of_finite_kernelPts_of_finrank_pos.solution
end

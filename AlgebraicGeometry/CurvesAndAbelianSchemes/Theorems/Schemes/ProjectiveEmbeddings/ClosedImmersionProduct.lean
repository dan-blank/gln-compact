import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.TensorSectionsMonoidal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.MorphismFromSections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.Pullback
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertScheme.FlatClosedSubschemeGluing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ClosedImmersions.DualNumberCriterion
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.ProperFlatNoetherianLocal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.ClosedImmersionTensor
section
namespace FermatProofs.S_AlgebraicGeometry_isAffineOpen_pullback_fst_preimage_inf_snd_preimage

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u

theorem _root_.AlgebraicGeometry.isAffineOpen_pullback_fst_preimage_inf_snd_preimage
    {X Y S : Scheme.{u}} [IsAffine S] (f : X ⟶ S) (g : Y ⟶ S)
    {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V) :
    IsAffineOpen (pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V) := by
  let φ := pullback.map (hU.fromSpec ≫ f) (hV.fromSpec ≫ g) f g hU.fromSpec hV.fromSpec (𝟙 S)
    (by simp) (by simp)
  have hrange : Scheme.Hom.opensRange φ = pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V := by
    ext x
    show x ∈ Set.range φ ↔ x ∈ ((pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V : (pullback f g).Opens) : Set _)
    rw [Scheme.Pullback.range_map, IsAffineOpen.range_fromSpec, IsAffineOpen.range_fromSpec]
    rfl
  rw [← hrange]
  exact isAffineOpen_opensRange φ
end S_AlgebraicGeometry_isAffineOpen_pullback_fst_preimage_inf_snd_preimage
end FermatProofs
end
section
namespace FermatProofs.S_AlgebraicGeometry_closure_range_pullback_fst_appTop_union_range_snd_appTop_eq_top

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u

namespace AffineProductSectionsAux

open TensorProduct

theorem closure_union_range_eq_top_of_injective {Γ Γ' A B : Type*} [CommRing Γ] [CommRing Γ'] [CommRing A] [CommRing B]
    (E : Γ →+* Γ') (hE : Function.Injective E) (F₁ : A → Γ) (F₂ : B → Γ) (X₁ X₂ : Set Γ')
    (h₁ : E '' Set.range F₁ = X₁) (h₂ : E '' Set.range F₂ = X₂) (h : Subring.closure (X₁ ∪ X₂) = ⊤) :
    Subring.closure (Set.range F₁ ∪ Set.range F₂) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : E x ∈ Subring.map E (Subring.closure (Set.range F₁ ∪ Set.range F₂)) := by
    rw [RingHom.map_closure, Set.image_union, h₁, h₂, h]; trivial
  obtain ⟨y, hy, hyx⟩ := Subring.mem_map.1 hx
  exact hE hyx ▸ hy

theorem core (R A B : Type u) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] :
    Subring.closure
      (Set.range (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R A))) (Spec.map (CommRingCat.ofHom (algebraMap R B)))).appTop ∪
       Set.range (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R A))) (Spec.map (CommRingCat.ofHom (algebraMap R B)))).appTop)
      = ⊤ := by
  classical
  set a := Spec.map (CommRingCat.ofHom (algebraMap R A)) with ha
  set b := Spec.map (CommRingCat.ofHom (algebraMap R B)) with hb
  let ι := pullbackSpecIso R A B

  let E : Γ(pullback a b, ⊤) →+* A ⊗[R] B := ((Scheme.ΓSpecIso (CommRingCat.of (A ⊗[R] B))).hom).hom.comp ι.inv.appTop.hom
  have hιbij : Function.Bijective ι.inv.appTop := by
    have h1 : ∀ y, ι.hom.appTop (ι.inv.appTop y) = y := fun y => by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]; rfl
    have h2 : ∀ y, ι.inv.appTop (ι.hom.appTop y) = y := fun y => by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]; rfl
    exact ⟨fun y y' h => by rw [← h1 y, ← h1 y', h], fun y => ⟨_, h2 y⟩⟩
  have hEinj : Function.Injective E := by
    show Function.Injective (fun x => (Scheme.ΓSpecIso (CommRingCat.of (A ⊗[R] B))).hom (ι.inv.appTop x))
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (A ⊗[R] B))).hom).1.comp hιbij.1
  have hE₁ : ∀ x, E ((pullback.fst a b).appTop x) =
      Algebra.TensorProduct.includeLeftRingHom ((Scheme.ΓSpecIso (CommRingCat.of A)).hom x) := by
    intro x
    have h1 : (pullback.fst a b).appTop ≫ ι.inv.appTop =
        (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] B))).appTop := by
      rw [← Scheme.Hom.comp_appTop, pullbackSpecIso_inv_fst]
    show ((pullback.fst a b).appTop ≫ ι.inv.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (A ⊗[R] B))).hom) x = _
    rw [← Category.assoc, h1, Scheme.ΓSpecIso_naturality]
    rfl
  have hE₂ : ∀ x, E ((pullback.snd a b).appTop x) =
      (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B) ((Scheme.ΓSpecIso (CommRingCat.of B)).hom x) := by
    intro x
    have h1 : (pullback.snd a b).appTop ≫ ι.inv.appTop =
        (Spec.map (CommRingCat.ofHom ((Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B) : B →+* A ⊗[R] B))).appTop := by
      rw [← Scheme.Hom.comp_appTop, pullbackSpecIso_inv_snd]
    show ((pullback.snd a b).appTop ≫ ι.inv.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (A ⊗[R] B))).hom) x = _
    rw [← Category.assoc, h1, Scheme.ΓSpecIso_naturality]
    rfl
  apply closure_union_range_eq_top_of_injective E hEinj _ _
    (Set.range (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] B))
    (Set.range (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B))
  · ext z; constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨_, (hE₁ x).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).hom).2 y
      exact ⟨_, ⟨x, rfl⟩, hE₁ x⟩
  · ext z; constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨_, (hE₂ x).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of B)).hom).2 y
      exact ⟨_, ⟨x, rfl⟩, hE₂ x⟩
  ·
    rw [Subring.eq_top_iff']
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact Subring.zero_mem _
    | tmul x y =>
      have : x ⊗ₜ[R] y = Algebra.TensorProduct.includeLeftRingHom x * (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B) y := by
        show x ⊗ₜ[R] y = x ⊗ₜ[R] (1 : B) * (1 : A) ⊗ₜ[R] y
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [this]
      exact Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨x, rfl⟩)) (Subring.subset_closure (Or.inr ⟨y, rfl⟩))
    | add x y hx hy => exact Subring.add_mem _ hx hy

end AffineProductSectionsAux

open AffineProductSectionsAux in
theorem _root_.AlgebraicGeometry.closure_range_pullback_fst_appTop_union_range_snd_appTop_eq_top
    {S : Scheme.{u}} [IsAffine S] {A B : CommRingCat.{u}} (a : Spec A ⟶ S) (b : Spec B ⟶ S) :
    Subring.closure
      (Set.range (pullback.fst a b).appTop ∪ Set.range (pullback.snd a b).appTop) = ⊤ := by
  classical

  let R : CommRingCat := Γ(S, ⊤)
  let α : R ⟶ A := Spec.preimage (a ≫ S.isoSpec.hom)
  let β : R ⟶ B := Spec.preimage (b ≫ S.isoSpec.hom)
  have hα : Spec.map α = a ≫ S.isoSpec.hom := Spec.map_preimage _
  have hβ : Spec.map β = b ≫ S.isoSpec.hom := Spec.map_preimage _
  let : Algebra R A := α.hom.toAlgebra
  let : Algebra R B := β.hom.toAlgebra
  have hα' : Spec.map (CommRingCat.ofHom (algebraMap R A)) = a ≫ S.isoSpec.hom := hα
  have hβ' : Spec.map (CommRingCat.ofHom (algebraMap R B)) = b ≫ S.isoSpec.hom := hβ
  let a₀ := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let b₀ := Spec.map (CommRingCat.ofHom (algebraMap R B))

  let κ : pullback a b ⟶ pullback a₀ b₀ :=
    pullback.map a b a₀ b₀ (𝟙 _) (𝟙 _) S.isoSpec.hom (by rw [Category.id_comp]; exact hα'.symm)
      (by rw [Category.id_comp]; exact hβ'.symm)
  have hκ : IsIso κ := by dsimp only [κ]; infer_instance

  have hκbij : Function.Bijective κ.appTop := by
    have h1 : ∀ y, κ.appTop ((inv κ).appTop y) = y := fun y => by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, IsIso.hom_inv_id, Scheme.Hom.id_appTop]; rfl
    have h2 : ∀ y, (inv κ).appTop (κ.appTop y) = y := fun y => by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, IsIso.inv_hom_id, Scheme.Hom.id_appTop]; rfl
    exact ⟨fun y y' h => by rw [← h2 y, ← h2 y', h], fun y => ⟨_, h1 y⟩⟩

  have hκ1 : κ ≫ pullback.fst a₀ b₀ = pullback.fst a b := by
    show pullback.lift _ _ _ ≫ _ = _
    rw [pullback.lift_fst, Category.comp_id]
  have hκ2 : κ ≫ pullback.snd a₀ b₀ = pullback.snd a b := by
    show pullback.lift _ _ _ ≫ _ = _
    rw [pullback.lift_snd, Category.comp_id]
  have hfst : ∀ x, (pullback.fst a b).appTop x = κ.appTop ((pullback.fst a₀ b₀).appTop x) := fun x => by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hκ1]
  have hsnd : ∀ x, (pullback.snd a b).appTop x = κ.appTop ((pullback.snd a₀ b₀).appTop x) := fun x => by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hκ2]

  have hcore := core R A B
  rw [Subring.eq_top_iff']
  intro y
  obtain ⟨x, rfl⟩ := hκbij.2 y
  have hx : x ∈ Subring.closure (Set.range (pullback.fst a₀ b₀).appTop ∪ Set.range (pullback.snd a₀ b₀).appTop) := by
    rw [hcore]; trivial
  have : κ.appTop.hom x ∈ Subring.map κ.appTop.hom
      (Subring.closure (Set.range (pullback.fst a₀ b₀).appTop ∪ Set.range (pullback.snd a₀ b₀).appTop)) :=
    Subring.mem_map.2 ⟨x, hx, rfl⟩
  rw [RingHom.map_closure, Set.image_union] at this
  refine Subring.closure_mono ?_ this
  apply Set.union_subset_union
  · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩; exact ⟨z, hfst z⟩
  · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩; exact ⟨z, hsnd z⟩
end S_AlgebraicGeometry_closure_range_pullback_fst_appTop_union_range_snd_appTop_eq_top
end FermatProofs
end
section
namespace FermatProofs.S_AlgebraicGeometry_isAffineOpen_pullback_fst_preimage_inf_snd_preimage_and_closure_eq_top

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u

namespace AffineProductGenerators

end AffineProductGenerators

open FermatProofs.S_AlgebraicGeometry_bijective_appTop_of_isProper_of_flat_of_isAdicComplete.GlobalSectionsDegreeZero (appLE_congr_hom)
open FermatProofs.S_AlgebraicGeometry_closure_range_pullback_fst_appTop_union_range_snd_appTop_eq_top.AffineProductSectionsAux (closure_union_range_eq_top_of_injective)
open FermatProofs.S_AlgebraicGeometry_formallyUnramified_of_forall_etale_pullback_snd.UnramifiedOfEtaleFibres (appLE_fromSpec_top)
open AffineProductGenerators in
theorem _root_.AlgebraicGeometry.isAffineOpen_pullback_fst_preimage_inf_snd_preimage_and_closure_eq_top
    {X Y S : Scheme.{u}} [IsAffine S] (f : X ⟶ S) (g : Y ⟶ S)
    {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V) :
    IsAffineOpen (pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V) ∧
    Subring.closure
      (Set.range (fun s : Γ(X, U) =>
          (pullback f g).presheaf.map
            (homOfLE (inf_le_left : pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V ≤ pullback.fst f g ⁻¹ᵁ U)).op
            ((pullback.fst f g).app U s)) ∪
        Set.range (fun t : Γ(Y, V) =>
          (pullback f g).presheaf.map
            (homOfLE (inf_le_right : pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V ≤ pullback.snd f g ⁻¹ᵁ V)).op
            ((pullback.snd f g).app V t))) = ⊤ := by
  classical
  let a := hU.fromSpec ≫ f
  let b := hV.fromSpec ≫ g
  let φ := pullback.map a b f g hU.fromSpec hV.fromSpec (𝟙 S) (by simp [a]) (by simp [b])
  have hrange : Scheme.Hom.opensRange φ = pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V := by
    ext x
    show x ∈ Set.range φ ↔ x ∈ ((pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V : (pullback f g).Opens) : Set _)
    rw [Scheme.Pullback.range_map, IsAffineOpen.range_fromSpec, IsAffineOpen.range_fromSpec]
    rfl
  refine ⟨AlgebraicGeometry.isAffineOpen_pullback_fst_preimage_inf_snd_preimage f g hU hV, ?_⟩
  set W := pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V with hWdef
  have hWeq : W = φ ''ᵁ ⊤ := by rw [Scheme.Hom.image_top_eq_opensRange, hrange]
  have hle : (⊤ : (pullback a b).Opens) ≤ φ ⁻¹ᵁ W := by
    rw [hWeq, Scheme.Hom.preimage_image_eq]

  let ψ := φ.appLE W ⊤ hle
  have hψ : Function.Bijective ψ := by
    apply (Scheme.Hom.appLE_congr φ hle hWeq rfl (fun k => Function.Bijective k)).2
    show Function.Bijective (φ.appLE (φ ''ᵁ ⊤) ⊤ (Scheme.Hom.preimage_image_eq φ ⊤).ge)
    rw [← Scheme.Hom.appIso_hom']
    exact ConcreteCategory.bijective_of_isIso _
  have hUle : (⊤ : (Spec Γ(X, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U := by rw [IsAffineOpen.fromSpec_preimage_self]
  have hVle : (⊤ : (Spec Γ(Y, V)).Opens) ≤ hV.fromSpec ⁻¹ᵁ V := by rw [IsAffineOpen.fromSpec_preimage_self]
  have hφ1 : φ ≫ pullback.fst f g = pullback.fst a b ≫ hU.fromSpec := by
    show pullback.lift _ _ _ ≫ _ = _; rw [pullback.lift_fst]
  have hφ2 : φ ≫ pullback.snd f g = pullback.snd a b ≫ hV.fromSpec := by
    show pullback.lift _ _ _ ≫ _ = _; rw [pullback.lift_snd]
  have hφU : (⊤ : (pullback a b).Opens) ≤ (pullback.fst a b ≫ hU.fromSpec) ⁻¹ᵁ U := by
    show ⊤ ≤ pullback.fst a b ⁻¹ᵁ (hU.fromSpec ⁻¹ᵁ U)
    rw [IsAffineOpen.fromSpec_preimage_self]; exact le_top
  have hφV : (⊤ : (pullback a b).Opens) ≤ (pullback.snd a b ≫ hV.fromSpec) ⁻¹ᵁ V := by
    show ⊤ ≤ pullback.snd a b ⁻¹ᵁ (hV.fromSpec ⁻¹ᵁ V)
    rw [IsAffineOpen.fromSpec_preimage_self]; exact le_top

  have key1 : ∀ s : Γ(X, U), ψ ((pullback.fst f g).appLE U W inf_le_left s) =
      (pullback.fst a b).appTop ((Scheme.ΓSpecIso Γ(X, U)).inv s) := by
    intro s
    have m1 := Scheme.Hom.appLE_comp_appLE φ (pullback.fst f g) U W ⊤ inf_le_left hle
    have m2 : (φ ≫ pullback.fst f g).appLE U ⊤ (by rw [hφ1]; exact hφU) =
        (pullback.fst a b ≫ hU.fromSpec).appLE U ⊤ hφU := appLE_congr_hom hφ1 U ⊤ _ _
    have m3 := Scheme.Hom.appLE_comp_appLE (pullback.fst a b) hU.fromSpec U ⊤ ⊤ hUle le_top
    have m4 : (pullback.fst a b).appLE ⊤ ⊤ le_top = (pullback.fst a b).appTop := Scheme.Hom.appLE_eq_app _
    calc ψ ((pullback.fst f g).appLE U W inf_le_left s)
        = ((pullback.fst f g).appLE U W inf_le_left ≫ ψ) s := rfl
      _ = ((pullback.fst a b ≫ hU.fromSpec).appLE U ⊤ hφU) s := by rw [show ψ = φ.appLE W ⊤ hle from rfl, m1, m2]
      _ = (hU.fromSpec.appLE U ⊤ hUle ≫ (pullback.fst a b).appLE ⊤ ⊤ le_top) s := by rw [m3]
      _ = (pullback.fst a b).appTop ((Scheme.ΓSpecIso Γ(X, U)).inv s) := by
          rw [CommRingCat.comp_apply, appLE_fromSpec_top hU hUle, m4]
  have key2 : ∀ t : Γ(Y, V), ψ ((pullback.snd f g).appLE V W inf_le_right t) =
      (pullback.snd a b).appTop ((Scheme.ΓSpecIso Γ(Y, V)).inv t) := by
    intro t
    have m1 := Scheme.Hom.appLE_comp_appLE φ (pullback.snd f g) V W ⊤ inf_le_right hle
    have m2 : (φ ≫ pullback.snd f g).appLE V ⊤ (by rw [hφ2]; exact hφV) =
        (pullback.snd a b ≫ hV.fromSpec).appLE V ⊤ hφV := appLE_congr_hom hφ2 V ⊤ _ _
    have m3 := Scheme.Hom.appLE_comp_appLE (pullback.snd a b) hV.fromSpec V ⊤ ⊤ hVle le_top
    have m4 : (pullback.snd a b).appLE ⊤ ⊤ le_top = (pullback.snd a b).appTop := Scheme.Hom.appLE_eq_app _
    calc ψ ((pullback.snd f g).appLE V W inf_le_right t)
        = ((pullback.snd f g).appLE V W inf_le_right ≫ ψ) t := rfl
      _ = ((pullback.snd a b ≫ hV.fromSpec).appLE V ⊤ hφV) t := by rw [show ψ = φ.appLE W ⊤ hle from rfl, m1, m2]
      _ = (hV.fromSpec.appLE V ⊤ hVle ≫ (pullback.snd a b).appLE ⊤ ⊤ le_top) t := by rw [m3]
      _ = (pullback.snd a b).appTop ((Scheme.ΓSpecIso Γ(Y, V)).inv t) := by
          rw [CommRingCat.comp_apply, appLE_fromSpec_top hV hVle, m4]

  show Subring.closure (Set.range (fun s : Γ(X, U) => (pullback.fst f g).appLE U W inf_le_left s) ∪
    Set.range (fun t : Γ(Y, V) => (pullback.snd f g).appLE V W inf_le_right t)) = ⊤
  apply closure_union_range_eq_top_of_injective ψ.hom hψ.1 _ _
    (Set.range (pullback.fst a b).appTop) (Set.range (pullback.snd a b).appTop)
  · ext z; constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨_, (key1 s).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso Γ(X, U)).inv).2 y
      exact ⟨_, ⟨s, rfl⟩, key1 s⟩
  · ext z; constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨_, (key2 t).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨t, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso Γ(Y, V)).inv).2 y
      exact ⟨_, ⟨t, rfl⟩, key2 t⟩
  · exact AlgebraicGeometry.closure_range_pullback_fst_appTop_union_range_snd_appTop_eq_top a b
end S_AlgebraicGeometry_isAffineOpen_pullback_fst_preimage_inf_snd_preimage_and_closure_eq_top
end FermatProofs
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ClosedImmersionBySections_pullback_fst_tensor_pullback_snd

namespace AlgebraicGeometry p2m_export "AlgebraicGeometry" "Scheme.Hom.congr_app Scheme.Opens.topIso_inv Surjective HasAffineProperty HasAffineProperty.iff_of_iSup_eq_top Scheme.Modules.pullback Scheme.Hom morphismRestrict_appTop Proj.basicOpenIsoSpec Scheme.preimage_basicOpen Spec Spec.map Proj.basicOpenToSpec Scheme.ΓSpecIso_inv_naturality Scheme Scheme.mem_basicOpen'' Scheme.Hom.appTop Proj.mem_basicOpen Scheme.Hom.comp_appTop Proj Scheme.Hom.naturality IsClosedImmersion Proj.stalkIso' Proj.basicOpenIsoSpec_inv_ι Proj.isAffineOpen_basicOpen Proj.basicOpen Proj.basicOpenIsoAway_hom IsAffineOpen Scheme.Modules Scheme.Hom.preimage_iSup Scheme.Opens Proj.iSup_basicOpen_eq_top Scheme.Opens.ι_image_top Scheme.Opens.ι_appTop Proj.awayToSection Proj.basicOpenToSpec_app_top Proj.basicOpenIsoSpec_hom Scheme.Modules.map_smul ProjectiveSpectrum.Proj.awayToSection_germ Scheme.ΓSpecIso Scheme.Modules.ProjPresentation Scheme.Modules.ClosedImmersionBySections ProjSpace.π ProjSpace.irrelevant_le_span_X ProjSpace.X_mem_one ProjSpace.awayι_comp_π ProjSpace.ratio ProjSpace.ratio_self ProjSpace.adjoin_range_ratio Scheme.Modules.tensorSections Scheme.Modules.tensorSections_smul_left Scheme.Modules.tensorSections_smul_right Scheme.Modules.map_homOfLE_tensorSections Scheme.Modules.IsFrameOn Scheme.Modules.IsFrameOn.tensorSections_monoidalV2 Scheme.Modules.exists_projPresentation_of_iSup_eq_top Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq isAffineOpen_pullback_fst_preimage_inf_snd_preimage_and_closure_eq_top" namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "Hom.congr_app mem_basicOpen basicOpen_res Opens.topIso_inv basicOpen_of_isUnit Modules.pullback Hom mk Γ topIso preimage_basicOpen ΓSpecIso_inv_naturality mem_basicOpen'' Hom.appTop Hom.comp_appTop Hom.naturality affineOpens basicOpen Modules Hom.preimage_iSup Opens Opens.ι_image_top Opens.ι_appTop Modules.map_smul ΓSpecIso Modules.ProjPresentation Modules.ClosedImmersionBySections Modules.tensorSections Modules.tensorSections_smul_left Modules.tensorSections_smul_right Modules.map_homOfLE_tensorSections Modules.IsFrameOn Modules.IsFrameOn.tensorSections_monoidalV2 Modules.exists_projPresentation_of_iSup_eq_top Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq" namespace Modules p2m_export "AlgebraicGeometry.Scheme.Modules" "pullback presheaf Hom map_smul tensor ProjPresentation ClosedImmersionBySections tensorSections tensorSections_smul_left tensorSections_smul_right map_homOfLE_tensorSections IsFrameOn IsFrameOn.tensorSections_monoidalV2 exists_projPresentation_of_iSup_eq_top ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq" namespace IsFrameOn p2m_export "AlgebraicGeometry.Scheme.Modules.IsFrameOn" "mono map tensorSections_monoidalV2" end AlgebraicGeometry.Scheme.Modules.IsFrameOn
namespace AlgebraicGeometry.Scheme.Modules.IsFrameOn
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.IsFrameOn" in
private alias _root_.AlgebraicGeometry.Scheme.Modules.IsFrameOn.tensorSections :=
  AlgebraicGeometry.Scheme.Modules.IsFrameOn.tensorSections_monoidalV2

end AlgebraicGeometry.Scheme.Modules.IsFrameOn
p2m_export "" "AlgebraicGeometry.Scheme.Modules.IsFrameOn.tensorSections"
set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ClosedImmersionBySections_pullback_fst_tensor_pullback_snd.AlgebraicGeometry Opposite TopologicalSpace"

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

noncomputable section

namespace SegreClosedImmersion

section Maps

variable {X : Scheme.{u}}

theorem surjective_comp_eqToHom {A : CommRingCat.{u}} {U V : X.Opens} (h : U = V)
    (a : A ⟶ X.presheaf.obj (op V)) (ha : Function.Surjective a) :
    Function.Surjective (a ≫ X.presheaf.map (eqToHom h).op) := by
  cases h
  rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
  exact ha

end Maps

section Scalars

variable (R : Type u) [CommRing R] (N : ℕ)

open FermatProofs.S_AlgebraicGeometry_Scheme_IdealSheafData_exists_forall_comap_iota_eq_of_iSup_eq_top.IdealSheafGluing (pmap_congr pmap_pmap pmap_self)
open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ClosedImmersionBySections_tensor_of_projPresentation_monoidalV2.SegreClosedImmersion (DD PP)
theorem awayToSection_algebraMap (i : Fin (N + 1)) (r : R) :
    Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i)
        (algebraMap R (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
          (MvPolynomial.X i)) r) =
      (PP R N).presheaf.map (homOfLE (le_top : DD R N i ≤ ⊤)).op
        ((ProjSpace.π R N).appTop ((Scheme.ΓSpecIso (.of R)).inv r)) := by
  set 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R with h𝒜
  set A := HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i) with hA

  have h1 : (DD R N i).ι ≫ ProjSpace.π R N =
      (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X i) (ProjSpace.X_mem_one R N i) one_pos).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
    rw [← Iso.inv_comp_eq, ← Category.assoc, Proj.basicOpenIsoSpec_inv_ι]
    exact ProjSpace.awayι_comp_π R N i
  have h2 := congrArg (fun φ => Scheme.Hom.appTop φ ((Scheme.ΓSpecIso (.of R)).inv r)) h1
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h2

  have h3 : (Spec.map (CommRingCat.ofHom (algebraMap R A))).appTop ((Scheme.ΓSpecIso (.of R)).inv r) =
      (Scheme.ΓSpecIso (.of A)).inv (algebraMap R A r) := by
    have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R A))
    exact (ConcreteCategory.congr_hom this r).symm
  rw [h3, Proj.basicOpenIsoSpec_hom] at h2
  have h4 : (Proj.basicOpenToSpec 𝒜 (MvPolynomial.X i)).appTop ((Scheme.ΓSpecIso (.of A)).inv (algebraMap R A r)) =
      (DD R N i).topIso.inv (Proj.awayToSection 𝒜 (MvPolynomial.X i) (algebraMap R A r)) := by
    change (Proj.basicOpenToSpec 𝒜 (MvPolynomial.X i)).app ⊤ _ = _
    rw [Proj.basicOpenToSpec_app_top]
    change (DD R N i).topIso.inv (Proj.awayToSection 𝒜 (MvPolynomial.X i)
      ((Scheme.ΓSpecIso (.of A)).hom ((Scheme.ΓSpecIso (.of A)).inv (algebraMap R A r)))) = _
    rw [Iso.inv_hom_id_apply]
  rw [h4, Scheme.Opens.topIso_inv, Scheme.Opens.ι_appTop] at h2

  have h2' : ((PP R N).presheaf.map (homOfLE (le_top : (DD R N i).ι ''ᵁ ⊤ ≤ ⊤)).op)
        ((ProjSpace.π R N).appTop ((Scheme.ΓSpecIso (.of R)).inv r)) =
      ((PP R N).presheaf.map (eqToHom (DD R N i).ι_image_top).op)
        (Proj.awayToSection 𝒜 (MvPolynomial.X i) (algebraMap R A r)) := h2
  have h5 := congrArg ((PP R N).presheaf.map (eqToHom (DD R N i).ι_image_top.symm).op) h2'
  rw [pmap_pmap, pmap_pmap, pmap_self] at h5
  rw [← h5]
  exact pmap_congr _ _ _

variable {R N}

theorem app_awayToSection_algebraMap {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} (φ : X ⟶ PP R N)
    (hφ : φ ≫ ProjSpace.π R N = f) (i : Fin (N + 1)) (r : R) :
    φ.app (DD R N i) (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i)
        (algebraMap R (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
          (MvPolynomial.X i)) r)) =
      X.presheaf.map (homOfLE (le_top : φ ⁻¹ᵁ DD R N i ≤ ⊤)).op (f.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) := by
  rw [awayToSection_algebraMap]
  have nat := Scheme.Hom.naturality φ (homOfLE (le_top : DD R N i ≤ ⊤)).op
  have h := ConcreteCategory.congr_hom nat ((ProjSpace.π R N).appTop ((Scheme.ΓSpecIso (.of R)).inv r))
  change φ.app (DD R N i) ((PP R N).presheaf.map (homOfLE (le_top : DD R N i ≤ ⊤)).op
      ((ProjSpace.π R N).appTop ((Scheme.ΓSpecIso (.of R)).inv r))) =
    X.presheaf.map ((Opens.map φ.base).map (homOfLE (le_top : DD R N i ≤ ⊤)).op.unop).op
      (φ.appTop ((ProjSpace.π R N).appTop ((Scheme.ΓSpecIso (.of R)).inv r))) at h
  rw [h, ← hφ, Scheme.Hom.comp_appTop]
  exact pmap_congr _ _ _

end Scalars

section Generation

variable (R : Type u) [CommRing R] (N : ℕ)

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ClosedImmersionBySections_tensor_of_projPresentation_monoidalV2.SegreClosedImmersion (DD PP)
theorem mem_closure_awayToSection (i : Fin (N + 1)) (x : Γ(PP R N, DD R N i)) :
    x ∈ Subring.closure
      (Set.range (fun r : R => Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
          (MvPolynomial.X i) (algebraMap R _ r)) ∪
        Set.range (fun a : Fin (N + 1) => Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
          (MvPolynomial.X i) (ProjSpace.ratio R N i a))) := by
  set 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R with h𝒜
  have : IsIso (Proj.awayToSection 𝒜 (MvPolynomial.X i)) := by
    rw [← Proj.basicOpenIsoAway_hom 𝒜 (MvPolynomial.X i) (ProjSpace.X_mem_one R N i) one_pos]
    infer_instance
  obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Proj.awayToSection 𝒜 (MvPolynomial.X i))).2 x
  have hz : z ∈ (Algebra.adjoin R (Set.range (ProjSpace.ratio R N i))).toSubring := by
    rw [ProjSpace.adjoin_range_ratio]; trivial
  rw [Algebra.adjoin_eq_ring_closure] at hz
  have hz' : (Proj.awayToSection 𝒜 (MvPolynomial.X i)).hom z ∈
      (Subring.closure (Set.range (algebraMap R _) ∪ Set.range (ProjSpace.ratio R N i))).map
        (Proj.awayToSection 𝒜 (MvPolynomial.X i)).hom :=
    Subring.mem_map.mpr ⟨z, hz, rfl⟩
  rw [RingHom.map_closure] at hz'
  refine Subring.closure_mono ?_ hz'
  rintro _ ⟨w, hw, rfl⟩
  rcases hw with ⟨r, rfl⟩ | ⟨a, rfl⟩
  · exact Or.inl ⟨r, rfl⟩
  · exact Or.inr ⟨a, rfl⟩

end Generation

section Two

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
  {L M : X.Modules} {N N' : ℕ} (𝔓 : L.ProjPresentation f N) (𝔔 : M.ProjPresentation f N')

variable {𝔓 𝔔}

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ClosedImmersionBySections_tensor_of_projPresentation_monoidalV2.SegreClosedImmersion (KK chart idx isFrameOn_map isFrameOn_σ map_ρ ratioFunction_smul restrict_smul_eq rfun smul_left_injective_of_isFrameOn ρ)
theorem ratioFunction_segre_eq (𝔖 : (L ⊗ M).ProjPresentation f (KK N N')) (hσ : 𝔖.σ = ρ 𝔓 𝔔)
    (k l : Fin (KK N N' + 1)) {O : X.Opens} (hOk : O ≤ chart 𝔖 k)
    (hOi : O ≤ chart 𝔓 (idx N N' k).1) (hOj : O ≤ chart 𝔔 (idx N N' k).2) :
    X.presheaf.map (homOfLE hOk).op (rfun 𝔖 k l) =
      X.presheaf.map (homOfLE hOi).op (rfun 𝔓 (idx N N' k).1 (idx N N' l).1) *
        X.presheaf.map (homOfLE hOj).op (rfun 𝔔 (idx N N' k).2 (idx N N' l).2) := by
  have fk : Scheme.Modules.IsFrameOn ((L ⊗ M).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (ρ 𝔓 𝔔 k)) O := by
    have h := isFrameOn_σ 𝔖 k
    rw [hσ] at h
    exact isFrameOn_map h le_top hOk
  have hc : X.presheaf.map (homOfLE hOk).op (rfun 𝔖 k l) •
      (L ⊗ M).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (ρ 𝔓 𝔔 k) =
      (L ⊗ M).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (ρ 𝔓 𝔔 l) := by
    have h := ratioFunction_smul 𝔖 k l
    rw [hσ] at h
    exact restrict_smul_eq le_top hOk h
  have ha : X.presheaf.map (homOfLE hOi).op (rfun 𝔓 (idx N N' k).1 (idx N N' l).1) •
      L.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (𝔓.σ (idx N N' k).1) =
      L.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (𝔓.σ (idx N N' l).1) :=
    restrict_smul_eq le_top hOi (ratioFunction_smul 𝔓 _ _)
  have hb : X.presheaf.map (homOfLE hOj).op (rfun 𝔔 (idx N N' k).2 (idx N N' l).2) •
      M.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (𝔔.σ (idx N N' k).2) =
      M.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (𝔔.σ (idx N N' l).2) :=
    restrict_smul_eq le_top hOj (ratioFunction_smul 𝔔 _ _)
  have hab : (X.presheaf.map (homOfLE hOi).op (rfun 𝔓 (idx N N' k).1 (idx N N' l).1) *
        X.presheaf.map (homOfLE hOj).op (rfun 𝔔 (idx N N' k).2 (idx N N' l).2)) •
      (L ⊗ M).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (ρ 𝔓 𝔔 k) =
      (L ⊗ M).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (ρ 𝔓 𝔔 l) := by
    rw [map_ρ, map_ρ, ← ha, ← hb, Scheme.Modules.tensorSections_smul_left,
      Scheme.Modules.tensorSections_smul_right, ← mul_smul, mul_comm]
  exact smul_left_injective_of_isFrameOn fk (hc.trans hab.symm)

end Two

section Transport

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {M : X.Modules} {N : ℕ}

def copyOver {f f' : X ⟶ Spec (.of R)} (h : f = f') (𝔓 : M.ProjPresentation f N) : M.ProjPresentation f' N where
  σ := 𝔓.σ
  toProj := 𝔓.toProj
  toProj_π := 𝔓.toProj_π.trans h
  frame := 𝔓.frame
  app_ratio_smul := 𝔓.app_ratio_smul

end Transport

section Product

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)}
  {L : X.Modules} {M : Y.Modules} {N N' : ℕ}
  (𝔓 : L.ProjPresentation f N) (𝔔 : M.ProjPresentation g N')

open FermatProofs.S_AlgebraicGeometry_Scheme_IdealSheafData_exists_forall_comap_iota_eq_of_iSup_eq_top.IdealSheafGluing (pmap_congr pmap_pmap pmap_self)
open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ClosedImmersionBySections_tensor_of_projPresentation_monoidalV2.SegreClosedImmersion (DD KK PP chart chart_segre_le exists_segre iSup_standardOpen_eq_top idx isAffineOpen_standardOpen rfun)
set_option maxHeartbeats 3200000 in

theorem closedImmersionBySections (hφ : IsClosedImmersion 𝔓.toProj) (hψ : IsClosedImmersion 𝔔.toProj) :
    Scheme.Modules.ClosedImmersionBySections
      ((Scheme.Modules.pullback (pullback.fst f g)).obj L ⊗ (Scheme.Modules.pullback (pullback.snd f g)).obj M)
      (pullback.fst f g ≫ f) := by
  have := hφ
  have := hψ
  obtain ⟨𝔓', -, hto'⟩ :=
    Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq (pullback.fst f g) 𝔓
  obtain ⟨𝔔₀, -, hto₀⟩ :=
    Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq (pullback.snd f g) 𝔔
  let 𝔔' : ((Scheme.Modules.pullback (pullback.snd f g)).obj M).ProjPresentation (pullback.fst f g ≫ f) N' :=
    copyOver pullback.condition.symm 𝔔₀
  obtain ⟨𝔖, hσ, hW⟩ := exists_segre 𝔓' 𝔔'
  refine ⟨KK N N', 𝔖, ?_⟩

  have hcP : ∀ i, chart 𝔓' i = pullback.fst f g ⁻¹ᵁ chart 𝔓 i := fun i => by
    change 𝔓'.toProj ⁻¹ᵁ _ = _
    rw [hto']
    rfl
  have hcQ : ∀ j, chart 𝔔' j = pullback.snd f g ⁻¹ᵁ chart 𝔔 j := fun j => by
    change 𝔔₀.toProj ⁻¹ᵁ _ = _
    rw [hto₀]
    rfl
  have comp_eq_chart : ∀ k, chart 𝔖 k =
      pullback.fst f g ⁻¹ᵁ chart 𝔓 (idx N N' k).1 ⊓ pullback.snd f g ⁻¹ᵁ chart 𝔔 (idx N N' k).2 := fun k => by
    rw [← hcP, ← hcQ]
    exact le_antisymm (chart_segre_le 𝔖 hσ hW k) (hW k)
  have hU : ∀ i, IsAffineOpen (chart 𝔓 i) := fun i => (isAffineOpen_standardOpen R N i).preimage 𝔓.toProj
  have hV : ∀ j, IsAffineOpen (chart 𝔔 j) := fun j => (isAffineOpen_standardOpen R N' j).preimage 𝔔.toProj
  rw [HasAffineProperty.iff_of_iSup_eq_top (P := @IsClosedImmersion)
    (fun k => (⟨DD R (KK N N') k, isAffineOpen_standardOpen R (KK N N') k⟩ : (PP R (KK N N')).affineOpens))
    (iSup_standardOpen_eq_top (R := R) (N := KK N N'))]
  intro k
  obtain ⟨isAffineOpen_coverInter, hgen⟩ :=
    AlgebraicGeometry.isAffineOpen_pullback_fst_preimage_inf_snd_preimage_and_closure_eq_top
      f g (hU (idx N N' k).1) (hV (idx N N' k).2)

  have hO₁ : chart 𝔖 k ≤ pullback.fst f g ⁻¹ᵁ chart 𝔓 (idx N N' k).1 := (comp_eq_chart k).le.trans inf_le_left
  have hO₂ : chart 𝔖 k ≤ pullback.snd f g ⁻¹ᵁ chart 𝔔 (idx N N' k).2 := (comp_eq_chart k).le.trans inf_le_right
  have hO₁' : chart 𝔖 k ≤ chart 𝔓' (idx N N' k).1 := by rw [hcP]; exact hO₁
  have hO₂' : chart 𝔖 k ≤ chart 𝔔' (idx N N' k).2 := by rw [hcQ]; exact hO₂

  have key : ∀ (O : (pullback f g).Opens) (h₁ : O ≤ pullback.fst f g ⁻¹ᵁ chart 𝔓 (idx N N' k).1)
      (h₂ : O ≤ pullback.snd f g ⁻¹ᵁ chart 𝔔 (idx N N' k).2),
      O = pullback.fst f g ⁻¹ᵁ chart 𝔓 (idx N N' k).1 ⊓ pullback.snd f g ⁻¹ᵁ chart 𝔔 (idx N N' k).2 →
      Subring.closure
        (Set.range (fun s : Γ(X, chart 𝔓 (idx N N' k).1) =>
            (pullback f g).presheaf.map (homOfLE h₁).op ((pullback.fst f g).app (chart 𝔓 (idx N N' k).1) s)) ∪
          Set.range (fun t : Γ(Y, chart 𝔔 (idx N N' k).2) =>
            (pullback f g).presheaf.map (homOfLE h₂).op ((pullback.snd f g).app (chart 𝔔 (idx N N' k).2) t))) = ⊤ := by
    rintro O h₁ h₂ rfl
    exact hgen
  have hgenO := key (chart 𝔖 k) hO₁ hO₂ (comp_eq_chart k)

  have core : Function.Surjective (𝔖.toProj.app (DD R (KK N N') k)) := by
    let Im : Subring Γ(pullback f g, chart 𝔖 k) := (𝔖.toProj.app (DD R (KK N N') k)).hom.range
    suffices htop : (⊤ : Subring Γ(pullback f g, chart 𝔖 k)) ≤ Im by
      intro y
      obtain ⟨x, hx⟩ := RingHom.mem_range.mp (htop (Subring.mem_top y))
      exact ⟨x, hx⟩

    have hscal : ∀ r : R, (pullback f g).presheaf.map (homOfLE (le_top : chart 𝔖 k ≤ ⊤)).op
        ((pullback.fst f g ≫ f).appTop ((Scheme.ΓSpecIso (.of R)).inv r)) ∈ Im := fun r =>
      RingHom.mem_range.mpr ⟨_, app_awayToSection_algebraMap 𝔖.toProj 𝔖.toProj_π k r⟩
    have hrat : ∀ l, rfun 𝔖 k l ∈ Im := fun l => RingHom.mem_range.mpr ⟨_, rfl⟩

    have hseg : ∀ l, rfun 𝔖 k l =
        (pullback f g).presheaf.map (homOfLE hO₁').op (rfun 𝔓' (idx N N' k).1 (idx N N' l).1) *
          (pullback f g).presheaf.map (homOfLE hO₂').op (rfun 𝔔' (idx N N' k).2 (idx N N' l).2) := fun l => by
      have h := ratioFunction_segre_eq 𝔖 hσ k l (le_refl _) hO₁' hO₂'
      rwa [pmap_self] at h

    have hrP : ∀ a, (pullback f g).presheaf.map (homOfLE hO₁').op (rfun 𝔓' (idx N N' k).1 a) =
        (pullback f g).presheaf.map (homOfLE hO₁).op
          ((pullback.fst f g).app (chart 𝔓 (idx N N' k).1) (rfun 𝔓 (idx N N' k).1 a)) := fun a => by
      have e := ConcreteCategory.congr_hom (Scheme.Hom.congr_app hto' (DD R N (idx N N' k).1))
        (Proj.awayToSection _ (MvPolynomial.X (idx N N' k).1) (ProjSpace.ratio R N (idx N N' k).1 a))
      change rfun 𝔓' (idx N N' k).1 a = (pullback f g).presheaf.map _
        ((pullback.fst f g).app (chart 𝔓 (idx N N' k).1) (rfun 𝔓 (idx N N' k).1 a)) at e
      rw [e]
      exact (pmap_pmap _ _ _).trans (pmap_congr _ _ _)
    have hrQ : ∀ b, (pullback f g).presheaf.map (homOfLE hO₂').op (rfun 𝔔' (idx N N' k).2 b) =
        (pullback f g).presheaf.map (homOfLE hO₂).op
          ((pullback.snd f g).app (chart 𝔔 (idx N N' k).2) (rfun 𝔔 (idx N N' k).2 b)) := fun b => by
      have e := ConcreteCategory.congr_hom (Scheme.Hom.congr_app hto₀ (DD R N' (idx N N' k).2))
        (Proj.awayToSection _ (MvPolynomial.X (idx N N' k).2) (ProjSpace.ratio R N' (idx N N' k).2 b))
      change rfun 𝔔' (idx N N' k).2 b = (pullback f g).presheaf.map _
        ((pullback.snd f g).app (chart 𝔔 (idx N N' k).2) (rfun 𝔔 (idx N N' k).2 b)) at e
      rw [e]
      exact (pmap_pmap _ _ _).trans (pmap_congr _ _ _)
    have hrP1 : (pullback f g).presheaf.map (homOfLE hO₁).op
        ((pullback.fst f g).app (chart 𝔓 (idx N N' k).1) (rfun 𝔓 (idx N N' k).1 (idx N N' k).1)) = 1 := by
      rw [rfun, ProjSpace.ratio_self, map_one, map_one, map_one, map_one]
    have hrQ1 : (pullback f g).presheaf.map (homOfLE hO₂).op
        ((pullback.snd f g).app (chart 𝔔 (idx N N' k).2) (rfun 𝔔 (idx N N' k).2 (idx N N' k).2)) = 1 := by
      rw [rfun, ProjSpace.ratio_self, map_one, map_one, map_one, map_one]
    rw [← hgenO, Subring.closure_le]
    rintro y (⟨s, rfl⟩ | ⟨t, rfl⟩)
    ·
      obtain ⟨x, rfl⟩ := 𝔓.toProj.app_surjective (DD R N (idx N N' k).1) (isAffineOpen_standardOpen R N _) s
      let Φ : Γ(PP R N, DD R N (idx N N' k).1) →+* Γ(pullback f g, chart 𝔖 k) :=
        ((pullback f g).presheaf.map (homOfLE hO₁).op).hom.comp
          (((pullback.fst f g).app (chart 𝔓 (idx N N' k).1)).hom.comp (𝔓.toProj.app (DD R N (idx N N' k).1)).hom)
      change Φ x ∈ Im
      have hx := mem_closure_awayToSection R N (idx N N' k).1 x
      suffices hsub : (Subring.closure
          (Set.range (fun r : R => Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
              (MvPolynomial.X (idx N N' k).1) (algebraMap R _ r)) ∪
            Set.range (fun a : Fin (N + 1) => Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
              (MvPolynomial.X (idx N N' k).1) (ProjSpace.ratio R N (idx N N' k).1 a)))).map Φ ≤ Im from
        hsub (Subring.mem_map.mpr ⟨x, hx, rfl⟩)
      rw [RingHom.map_closure, Subring.closure_le]
      rintro _ ⟨w, hw, rfl⟩
      rcases hw with ⟨r, rfl⟩ | ⟨a, rfl⟩
      ·
        change (pullback f g).presheaf.map (homOfLE hO₁).op ((pullback.fst f g).app (chart 𝔓 (idx N N' k).1)
          (𝔓.toProj.app (DD R N (idx N N' k).1) (Proj.awayToSection _ (MvPolynomial.X (idx N N' k).1)
            (algebraMap R _ r)))) ∈ Im
        rw [app_awayToSection_algebraMap 𝔓.toProj 𝔓.toProj_π (idx N N' k).1 r]
        have nat := ConcreteCategory.congr_hom
          (Scheme.Hom.naturality (pullback.fst f g) (homOfLE (le_top : chart 𝔓 (idx N N' k).1 ≤ ⊤)).op)
          (f.appTop ((Scheme.ΓSpecIso (.of R)).inv r))
        change (pullback.fst f g).app (chart 𝔓 (idx N N' k).1)
            (X.presheaf.map (homOfLE (le_top : chart 𝔓 (idx N N' k).1 ≤ ⊤)).op
              (f.appTop ((Scheme.ΓSpecIso (.of R)).inv r))) =
          (pullback f g).presheaf.map
            ((Opens.map (pullback.fst f g).base).map (homOfLE (le_top : chart 𝔓 (idx N N' k).1 ≤ ⊤)).op.unop).op
            ((pullback.fst f g).appTop (f.appTop ((Scheme.ΓSpecIso (.of R)).inv r))) at nat
        rw [nat, pmap_pmap]
        have := hscal r
        rw [Scheme.Hom.comp_appTop] at this
        convert this using 2
        all_goals try rfl
      ·
        change (pullback f g).presheaf.map (homOfLE hO₁).op ((pullback.fst f g).app (chart 𝔓 (idx N N' k).1)
          (rfun 𝔓 (idx N N' k).1 a)) ∈ Im
        have h := hseg ((idx N N').symm (a, (idx N N' k).2))
        rw [Equiv.apply_symm_apply] at h
        change rfun 𝔖 k _ = (pullback f g).presheaf.map (homOfLE hO₁').op (rfun 𝔓' (idx N N' k).1 a) *
          (pullback f g).presheaf.map (homOfLE hO₂').op (rfun 𝔔' (idx N N' k).2 (idx N N' k).2) at h
        rw [hrP, hrQ, hrQ1, mul_one] at h
        rw [← h]
        exact hrat _
    ·
      obtain ⟨x, rfl⟩ := 𝔔.toProj.app_surjective (DD R N' (idx N N' k).2) (isAffineOpen_standardOpen R N' _) t
      let Φ : Γ(PP R N', DD R N' (idx N N' k).2) →+* Γ(pullback f g, chart 𝔖 k) :=
        ((pullback f g).presheaf.map (homOfLE hO₂).op).hom.comp
          (((pullback.snd f g).app (chart 𝔔 (idx N N' k).2)).hom.comp (𝔔.toProj.app (DD R N' (idx N N' k).2)).hom)
      change Φ x ∈ Im
      have hx := mem_closure_awayToSection R N' (idx N N' k).2 x
      suffices hsub : (Subring.closure
          (Set.range (fun r : R => Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N' + 1)) R)
              (MvPolynomial.X (idx N N' k).2) (algebraMap R _ r)) ∪
            Set.range (fun b : Fin (N' + 1) => Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N' + 1)) R)
              (MvPolynomial.X (idx N N' k).2) (ProjSpace.ratio R N' (idx N N' k).2 b)))).map Φ ≤ Im from
        hsub (Subring.mem_map.mpr ⟨x, hx, rfl⟩)
      rw [RingHom.map_closure, Subring.closure_le]
      rintro _ ⟨w, hw, rfl⟩
      rcases hw with ⟨r, rfl⟩ | ⟨b, rfl⟩
      ·
        change (pullback f g).presheaf.map (homOfLE hO₂).op ((pullback.snd f g).app (chart 𝔔 (idx N N' k).2)
          (𝔔.toProj.app (DD R N' (idx N N' k).2) (Proj.awayToSection _ (MvPolynomial.X (idx N N' k).2)
            (algebraMap R _ r)))) ∈ Im
        rw [app_awayToSection_algebraMap 𝔔.toProj 𝔔.toProj_π (idx N N' k).2 r]
        have nat := ConcreteCategory.congr_hom
          (Scheme.Hom.naturality (pullback.snd f g) (homOfLE (le_top : chart 𝔔 (idx N N' k).2 ≤ ⊤)).op)
          (g.appTop ((Scheme.ΓSpecIso (.of R)).inv r))
        change (pullback.snd f g).app (chart 𝔔 (idx N N' k).2)
            (Y.presheaf.map (homOfLE (le_top : chart 𝔔 (idx N N' k).2 ≤ ⊤)).op
              (g.appTop ((Scheme.ΓSpecIso (.of R)).inv r))) =
          (pullback f g).presheaf.map
            ((Opens.map (pullback.snd f g).base).map (homOfLE (le_top : chart 𝔔 (idx N N' k).2 ≤ ⊤)).op.unop).op
            ((pullback.snd f g).appTop (g.appTop ((Scheme.ΓSpecIso (.of R)).inv r))) at nat
        rw [nat, pmap_pmap]
        have := hscal r
        have hc : (pullback.fst f g ≫ f).appTop = (pullback.snd f g ≫ g).appTop := by rw [pullback.condition]
        rw [hc, Scheme.Hom.comp_appTop] at this
        convert this using 2
        all_goals try rfl
      ·
        change (pullback f g).presheaf.map (homOfLE hO₂).op ((pullback.snd f g).app (chart 𝔔 (idx N N' k).2)
          (rfun 𝔔 (idx N N' k).2 b)) ∈ Im
        have h := hseg ((idx N N').symm ((idx N N' k).1, b))
        rw [Equiv.apply_symm_apply] at h
        change rfun 𝔖 k _ = (pullback f g).presheaf.map (homOfLE hO₁').op (rfun 𝔓' (idx N N' k).1 (idx N N' k).1) *
          (pullback f g).presheaf.map (homOfLE hO₂').op (rfun 𝔔' (idx N N' k).2 b) at h
        rw [hrP, hrQ, hrP1, one_mul] at h
        rw [← h]
        exact hrat _
  constructor
  · change IsAffineOpen (chart 𝔖 k)
    rw [comp_eq_chart]
    exact isAffineOpen_coverInter
  · rw [morphismRestrict_appTop]
    have main : ∀ O : (PP R (KK N N')).Opens, O = DD R (KK N N') k → Function.Surjective (𝔖.toProj.app O) := by
      rintro O rfl
      exact core
    exact surjective_comp_eqToHom _ _ (main _ (Scheme.Opens.ι_image_top _))

end Product

end SegreClosedImmersion

end

theorem _root_.AlgebraicGeometry.Scheme.Modules.ClosedImmersionBySections.pullback_fst_tensor_pullback_snd
    {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
    (L : X.Modules) (hL : Scheme.Modules.ClosedImmersionBySections L f)
    (M : Y.Modules) (hM : Scheme.Modules.ClosedImmersionBySections M g) :
    Scheme.Modules.ClosedImmersionBySections
      ((Scheme.Modules.pullback (pullback.fst f g)).obj L ⊗ (Scheme.Modules.pullback (pullback.snd f g)).obj M)
      (pullback.fst f g ≫ f) := by
  obtain ⟨N, 𝔓, hφ⟩ := hL
  obtain ⟨N', 𝔔, hψ⟩ := hM
  exact SegreClosedImmersion.closedImmersionBySections 𝔓 𝔔 hφ hψ
end S_AlgebraicGeometry_Scheme_Modules_ClosedImmersionBySections_pullback_fst_tensor_pullback_snd
end FermatProofs
end

import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationPicZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisedAbelianScheme
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.TheoremOfTheSquare
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianIntegralOverField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianGeometricallyIntegralOverField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.CubeBasePointFree
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.TensorSectionsMonoidal
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_exists_isFrameOn_iSup_eq_top_of_iso_tensor_self_of_finrank_pos

namespace AlgebraicGeometry p2m_export "AlgebraicGeometry" "Scheme.Modules.Hom.app_smul Surjective Scheme.IdealSheafData.support_comap IsProper Scheme.Modules.pullback Scheme.Hom GeometricallyIntegral Scheme.Modules.Hom.comp_app GeometricallyIrreducible Scheme.Modules.Hom QuasiCompact Spec IsIntegral Scheme.Modules.mapPresheaf_app Scheme Scheme.Modules.Hom.id_app QuasiCompact.compactSpace_of_compactSpace Scheme.Hom.comp_base isCommMonObj_of_isProper_of_geometricallyIntegral GeometricallyIrreducible.eq_geometrically Scheme.Modules.pullbackCongr Scheme.Modules.pullbackId Scheme.IdealSheafData.support_mul Scheme.Modules GeometricallyConnected geometrically Scheme.IdealSheafData Scheme.ΓSpecIso Scheme.Modules.IsInvertible Scheme.Modules.IsFrameOn Scheme.Modules.toUnitSection Scheme.Modules.zeroSchemeIdeal Scheme.Modules.pullbackSection Scheme.Modules.forall_nonempty_pullback_translate_tensor_iso_monoidalV2 Scheme.Modules.IsInvertible.comap_zeroSchemeIdeal_monoidalV2 Scheme.Modules.zeroSchemeIdeal_comp_eq_of_isIso_monoidalV2 Scheme.Modules.IsInvertible.tensor_monoidalV2 Scheme.Modules.IsInvertible.zeroSchemeIdeal_tensorHom_monoidalV2 exists_over_hom_base_closedPoint_eq_of_isClosed_singleton jacobsonSpace_of_locallyOfFiniteType Scheme.Modules.IsInvertible.genericPoint_notMem_support_zeroSchemeIdeal_monoidalV2" namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "Modules.Hom.app_smul IdealSheafData.support_comap ringCatSheaf Modules.pullback Hom.id_app Hom mk Γ Modules.Hom.comp_app Modules.Hom Modules.mapPresheaf_app Modules.Hom.id_app Hom.comp_base Hom.comp_app Modules.pullbackCongr Modules.pullbackId IdealSheafData.support_mul Modules Opens PresheafOfModules IdealSheafData ΓSpecIso" namespace Modules p2m_export "AlgebraicGeometry.Scheme.Modules" "Hom.app_smul pullback presheaf Hom.comp_app Hom mapPresheaf_app Hom.id_app pullbackCongr pullbackId tensor" namespace IsInvertible p2m_export "AlgebraicGeometry.Scheme.Modules.IsInvertible" "pullback mk" end IsInvertible end Modules end Scheme end AlgebraicGeometry
namespace AlgebraicGeometry p2m_export "AlgebraicGeometry" "Scheme.Modules.Hom.app_smul Surjective Scheme.IdealSheafData.support_comap IsProper Scheme.Modules.pullback Scheme.Hom GeometricallyIntegral Scheme.Modules.Hom.comp_app GeometricallyIrreducible Scheme.Modules.Hom QuasiCompact Spec IsIntegral Scheme.Modules.mapPresheaf_app Scheme Scheme.Modules.Hom.id_app QuasiCompact.compactSpace_of_compactSpace Scheme.Hom.comp_base isCommMonObj_of_isProper_of_geometricallyIntegral GeometricallyIrreducible.eq_geometrically Scheme.Modules.pullbackCongr Scheme.Modules.pullbackId Scheme.IdealSheafData.support_mul Scheme.Modules GeometricallyConnected geometrically Scheme.IdealSheafData Scheme.ΓSpecIso" namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "Modules.Hom.app_smul IdealSheafData.support_comap ringCatSheaf Modules.pullback Hom.id_app Hom mk Γ Modules.Hom.comp_app Modules.Hom Modules.mapPresheaf_app Modules.Hom.id_app Hom.comp_base Hom.comp_app Modules.pullbackCongr Modules.pullbackId IdealSheafData.support_mul Modules Opens PresheafOfModules IdealSheafData ΓSpecIso" namespace Modules p2m_export "AlgebraicGeometry.Scheme.Modules" "Hom.app_smul pullback presheaf Hom.comp_app Hom mapPresheaf_app Hom.id_app pullbackCongr pullbackId" end Modules end Scheme end AlgebraicGeometry
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules" in
alias AlgebraicGeometry.Scheme.Modules.zeroSchemeIdeal_comp_eq_of_isIso := AlgebraicGeometry.Scheme.Modules.zeroSchemeIdeal_comp_eq_of_isIso_monoidalV2
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.IsInvertible" in
alias AlgebraicGeometry.Scheme.Modules.IsInvertible.tensor := AlgebraicGeometry.Scheme.Modules.IsInvertible.tensor_monoidalV2
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.IsInvertible" in
alias AlgebraicGeometry.Scheme.Modules.IsInvertible.zeroSchemeIdeal_tensorHom := AlgebraicGeometry.Scheme.Modules.IsInvertible.zeroSchemeIdeal_tensorHom_monoidalV2
universe u

attribute [local instance] MvPolynomial.gradedAlgebra

section frames_two
p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry~Scheme.Modules.IsInvertible.comap_zeroSchemeIdeal~Scheme.Modules.zeroSchemeIdeal_comp_eq_of_isIso~Scheme.Modules.IsInvertible.tensor~Scheme.Modules.IsInvertible.isFrameOn_app_of_disjoint_support_zeroSchemeIdeal~Scheme.Modules.IsInvertible.genericPoint_notMem_support_zeroSchemeIdeal FermatProofs.S_AlgebraicGeometry_Polarisation_exists_isFrameOn_iSup_eq_top_of_iso_tensor_self_of_finrank_pos.AlgebraicGeometry TopologicalSpace NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

open scoped CategoryTheory.MonObj

namespace L3Sol

variable {k : Type u} [Field k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k)) [GrpObj (Over.mk t)]

abbrev Pt := Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t

noncomputable abbrev T (x : Pt t) : X ⟶ X :=
  (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ x)).left

noncomputable abbrev T' (z : Pt t) : X ⟶ X :=
  ((CartesianMonoidalCategory.toUnit (Over.mk t) ≫ z) * 𝟙 (Over.mk t)).left

noncomputable abbrev invT : X ⟶ X := ((𝟙 (Over.mk t))⁻¹ : Over.mk t ⟶ Over.mk t).left

theorem toUnit_comp_pt (x : Pt t) :
    CartesianMonoidalCategory.toUnit (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ≫ x = x := by
  have : CartesianMonoidalCategory.toUnit (Over.mk (𝟙 (Spec (CommRingCat.of k)))) = 𝟙 _ := Subsingleton.elim _ _
  rw [this]
  exact Category.id_comp x

theorem comp_T (z x : Pt t) :
    z ≫ (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ x)) = z * x := by
  rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, CartesianMonoidalCategory.comp_toUnit, toUnit_comp_pt]

theorem comp_T' (z x : Pt t) :
    x ≫ ((CartesianMonoidalCategory.toUnit (Over.mk t) ≫ z) * 𝟙 (Over.mk t)) = z * x := by
  rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, CartesianMonoidalCategory.comp_toUnit, toUnit_comp_pt]

theorem pt_mul (z x : Pt t) :
    (z * x).left.base (IsLocalRing.closedPoint k) = (T t x).base (z.left.base (IsLocalRing.closedPoint k)) := by
  rw [← comp_T t z x, Over.comp_left]
  rfl

theorem pt_mul' (z x : Pt t) :
    (z * x).left.base (IsLocalRing.closedPoint k) = (T' t z).base (x.left.base (IsLocalRing.closedPoint k)) := by
  rw [← comp_T' t z x, Over.comp_left]
  rfl

theorem pt_inv (x : Pt t) :
    (x⁻¹).left.base (IsLocalRing.closedPoint k) = (invT t).base (x.left.base (IsLocalRing.closedPoint k)) := by
  have h : x ≫ (𝟙 (Over.mk t))⁻¹ = x⁻¹ := by rw [GrpObj.comp_inv, Category.comp_id]
  rw [← h, Over.comp_left]
  rfl

theorem T'_inv_comp (z : Pt t) :
    ((CartesianMonoidalCategory.toUnit (Over.mk t) ≫ z⁻¹) * 𝟙 (Over.mk t)) ≫
      ((CartesianMonoidalCategory.toUnit (Over.mk t) ≫ z) * 𝟙 (Over.mk t)) = 𝟙 (Over.mk t) := by
  rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, CartesianMonoidalCategory.comp_toUnit,
    ← mul_assoc, GrpObj.comp_inv, mul_inv_cancel, one_mul]

theorem surjective_T' (z : Pt t) : Function.Surjective (T' t z).base := by
  intro y
  refine ⟨(T' t z⁻¹).base y, ?_⟩
  exact congrArg (fun f : Over.mk t ⟶ Over.mk t => f.left.base y) (T'_inv_comp t z)

theorem surjective_invT : Function.Surjective (invT t).base := by
  intro y
  refine ⟨(invT t).base y, ?_⟩
  have h : ((𝟙 (Over.mk t))⁻¹ : Over.mk t ⟶ Over.mk t) ≫ (𝟙 (Over.mk t))⁻¹ = 𝟙 _ := by
    rw [GrpObj.comp_inv, Category.comp_id, inv_inv]
  exact congrArg (fun f : Over.mk t ⟶ Over.mk t => f.left.base y) h

theorem preimage_ne_univ {α β : Type*} {f : α → β} (hf : Function.Surjective f) {D : Set β}
    (hD : D ≠ Set.univ) : f ⁻¹' D ≠ Set.univ := by
  intro h
  apply hD
  rw [Set.eq_univ_iff_forall] at h ⊢
  intro y
  obtain ⟨x, rfl⟩ := hf y
  exact h x

theorem exists_isClosed_singleton_mem_of_isOpen [JacobsonSpace X] {O : Set X} (hO : IsOpen O)
    (hne : O.Nonempty) : ∃ x ∈ O, IsClosed ({x} : Set X) := by
  by_contra h
  push Not at h
  have hsub : closedPoints X ⊆ Oᶜ := fun x hx hxO => h x hxO hx
  have := JacobsonSpace.closure_inter_closedPoints (X := X) isClosed_univ
  rw [Set.univ_inter] at this
  have h2 : closure (closedPoints X) ⊆ Oᶜ := closure_minimal hsub hO.isClosed_compl
  rw [this] at h2
  obtain ⟨x, hx⟩ := hne
  exact h2 (Set.mem_univ x) hx

end L3Sol

namespace L3Sol

variable {k : Type u} [Field k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k)) [GrpObj (Over.mk t)]

theorem T_inv_mul (y : Pt t) : T t (y⁻¹ * y) = 𝟙 X := by
  have h1 : (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ y⁻¹)) ≫
      (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ y)) = 𝟙 (Over.mk t) := by
    rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, CartesianMonoidalCategory.comp_toUnit,
      mul_assoc, GrpObj.comp_inv, inv_mul_cancel, mul_one]
  have h2 : (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ y⁻¹)) ≫
      (𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ y)) =
      𝟙 (Over.mk t) * (CartesianMonoidalCategory.toUnit (Over.mk t) ≫ (y⁻¹ * y)) := by
    rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, CartesianMonoidalCategory.comp_toUnit,
      mul_assoc]
    congr 1
    exact (MonObj.comp_mul (CartesianMonoidalCategory.toUnit (Over.mk t)) y⁻¹ y).symm
  exact congrArg CommaMorphism.left (h2.symm.trans h1)

theorem support_zeroSchemeIdeal_pullbackSection {X' : Scheme.{u}} (F : X' ⟶ X) {M : X.Modules}
    (hM : Scheme.Modules.IsInvertible M) (s : 𝟙_ X.Modules ⟶ M) :
    ((Scheme.Modules.zeroSchemeIdeal (Scheme.Modules.pullbackSection F s)).support : Set X') =
      F.base ⁻¹' ((Scheme.Modules.zeroSchemeIdeal s).support : Set X) := by
  rw [← hM.comap_zeroSchemeIdeal_monoidalV2 F s, Scheme.IdealSheafData.support_comap]
  rfl

theorem exists_pair_section [IsCommMonObj (Over.mk t)]
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (hsq : ∀ x y : Pt t,
      Nonempty ((Scheme.Modules.pullback (T t x)).obj L ⊗ (Scheme.Modules.pullback (T t y)).obj L ≅
        (Scheme.Modules.pullback (T t (x * y))).obj L ⊗ L))
    (θ : 𝟙_ X.Modules ⟶ L) (a : Pt t) :
    ∃ s : 𝟙_ X.Modules ⟶ L ⊗ L,
      ((Scheme.Modules.zeroSchemeIdeal s).support : Set X) =
        (T t a⁻¹).base ⁻¹' ((Scheme.Modules.zeroSchemeIdeal θ).support : Set X) ∪
          (T t a).base ⁻¹' ((Scheme.Modules.zeroSchemeIdeal θ).support : Set X) := by
  classical
  let Lp : Pt t → X.Modules := fun x => (Scheme.Modules.pullback (T t x)).obj L
  have hLp : ∀ x, Scheme.Modules.IsInvertible (Lp x) := fun x => hL.pullback _
  let θp : ∀ x, 𝟙_ X.Modules ⟶ Lp x := fun x => Scheme.Modules.pullbackSection (T t x) θ
  let s₀ : 𝟙_ X.Modules ⟶ Lp a⁻¹ ⊗ Lp a := (λ_ (𝟙_ X.Modules)).inv ≫ (θp a⁻¹ ⊗ₘ θp a)
  have hT1 : T t (a⁻¹ * a) = 𝟙 X := T_inv_mul t a
  have e1 : Lp (a⁻¹ * a) ≅ L :=
    (Scheme.Modules.pullbackCongr hT1).app L ≪≫ (Scheme.Modules.pullbackId X).app L
  have Φ : Lp a⁻¹ ⊗ Lp a ≅ L ⊗ L := (hsq a⁻¹ a).some ≪≫ whiskerRightIso e1 L
  refine ⟨s₀ ≫ Φ.hom, ?_⟩
  rw [Scheme.Modules.zeroSchemeIdeal_comp_eq_of_isIso]
  have hZ : Scheme.Modules.zeroSchemeIdeal s₀ =
      Scheme.Modules.zeroSchemeIdeal (θp a⁻¹) * Scheme.Modules.zeroSchemeIdeal (θp a) := by
    rw [Scheme.Modules.IsInvertible.zeroSchemeIdeal_tensorHom (hLp a⁻¹) (hLp a)]
  rw [hZ, Scheme.IdealSheafData.support_mul]
  simp only [TopologicalSpace.Closeds.coe_sup]
  rw [support_zeroSchemeIdeal_pullbackSection (T t a⁻¹) hL θ, support_zeroSchemeIdeal_pullbackSection (T t a) hL θ]

theorem pairFrames [IsAlgClosed k] [IsProper t] [IsIntegral X] [IsCommMonObj (Over.mk t)]
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (hsq : ∀ x y : Pt t,
      Nonempty ((Scheme.Modules.pullback (T t x)).obj L ⊗ (Scheme.Modules.pullback (T t y)).obj L ≅
        (Scheme.Modules.pullback (T t (x * y))).obj L ⊗ L))
    (θ : 𝟙_ X.Modules ⟶ L) (hθ : θ ≠ 0) :
    ∃ (N : ℕ) (σ : Fin (N + 1) → Γ(L ⊗ L, ⊤)) (U : Fin (N + 1) → X.Opens),
      iSup U = ⊤ ∧ ∀ i, Scheme.Modules.IsFrameOn (σ i) (U i) := by
  classical
  have : JacobsonSpace X := jacobsonSpace_of_locallyOfFiniteType t
  let D : Set X := ((Scheme.Modules.zeroSchemeIdeal θ).support : Set X)
  have hDc : IsClosed D := (Scheme.Modules.zeroSchemeIdeal θ).support.isClosed
  have hD : D ≠ Set.univ := fun h =>
    hL.genericPoint_notMem_support_zeroSchemeIdeal θ hθ (by
      have hm := Set.mem_univ (genericPoint X)
      rw [← h] at hm
      exact hm)
  have hL2 : Scheme.Modules.IsInvertible (L ⊗ L) := hL.tensor hL

  have key : ∀ u : X, IsClosed ({u} : Set X) →
      ∃ s : 𝟙_ X.Modules ⟶ L ⊗ L, u ∉ ((Scheme.Modules.zeroSchemeIdeal s).support : Set X) := by
    intro u hu
    obtain ⟨u₀, hu₀⟩ := exists_over_hom_base_closedPoint_eq_of_isClosed_singleton k t u hu

    have hA : IsClosed ((T' t u₀).base ⁻¹' D) := hDc.preimage (T' t u₀).base.hom.continuous
    have hAne : ((T' t u₀).base ⁻¹' D)ᶜ.Nonempty :=
      Set.nonempty_compl.2 (preimage_ne_univ (surjective_T' t u₀) hD)
    let g : X ⟶ X := invT t ≫ T' t u₀
    have hg : Function.Surjective g.base := by
      show Function.Surjective ((invT t ≫ T' t u₀).base)
      simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.coe_comp]
      exact (surjective_T' t u₀).comp (surjective_invT t)
    have hB : IsClosed (g.base ⁻¹' D) := hDc.preimage g.base.hom.continuous
    have hO : (((T' t u₀).base ⁻¹' D)ᶜ ∩ (g.base ⁻¹' D)ᶜ).Nonempty := by
      have := (IrreducibleSpace.isIrreducible_univ X).isPreirreducible _ _ hA.isOpen_compl hB.isOpen_compl
        (by simpa using hAne) (by simpa using Set.nonempty_compl.2 (preimage_ne_univ hg hD))
      simpa using this
    obtain ⟨pa, ⟨hpa1, hpa2⟩, hpac⟩ := exists_isClosed_singleton_mem_of_isOpen
      (hA.isOpen_compl.inter hB.isOpen_compl) hO
    obtain ⟨a, ha⟩ := exists_over_hom_base_closedPoint_eq_of_isClosed_singleton k t pa hpac
    obtain ⟨s, hs⟩ := exists_pair_section t L hL hsq θ a
    refine ⟨s, ?_⟩
    rw [hs]
    rintro (h1 | h2)
    · apply hpa2
      change (T t a⁻¹).base u ∈ D at h1
      rw [← hu₀, ← pt_mul, pt_mul', pt_inv, ha] at h1
      change (g.base) pa ∈ D
      simpa [g, Scheme.Hom.comp_base] using h1
    · apply hpa1
      change (T t a).base u ∈ D at h2
      rw [← hu₀, ← pt_mul, pt_mul', ha] at h2
      exact h2

  choose sOf hsOf using key
  let CP := {u : X // IsClosed ({u} : Set X)}
  let W : CP → X.Opens := fun u =>
    ⟨((Scheme.Modules.zeroSchemeIdeal (sOf u.1 u.2)).support : Set X)ᶜ,
      (Scheme.Modules.zeroSchemeIdeal (sOf u.1 u.2)).support.isClosed.isOpen_compl⟩
  have hcov : (⋃ u : CP, (W u : Set X)) = Set.univ := by
    by_contra hne
    have hC : IsClosed (⋃ u : CP, (W u : Set X))ᶜ := (isOpen_iUnion fun u => (W u).isOpen).isClosed_compl
    obtain ⟨x, hx, hxc⟩ : ∃ x ∈ (⋃ u : CP, (W u : Set X))ᶜ, IsClosed ({x} : Set X) := by
      have hne' : ((⋃ u : CP, (W u : Set X))ᶜ).Nonempty := Set.nonempty_compl.2 hne
      have := JacobsonSpace.closure_inter_closedPoints (X := X) hC
      by_contra h
      push Not at h
      have hempty : (⋃ u : CP, (W u : Set X))ᶜ ∩ closedPoints X = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun y hy => h y hy.1 hy.2
      rw [hempty, closure_empty] at this
      exact hne'.ne_empty this.symm
    exact hx (Set.mem_iUnion.2 ⟨⟨x, hxc⟩, hsOf x hxc⟩)

  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace t
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun u : CP => (W u : Set X)) (fun u => (W u).isOpen)
    hcov.symm.le
  have hFne : F.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have hx := hF (Set.mem_univ (genericPoint X))
    simp at hx
  obtain ⟨N, hN⟩ : ∃ N, F.card = N + 1 := ⟨F.card - 1, (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 hFne)).symm⟩
  let enum : Fin (N + 1) ≃ F := (F.equivFinOfCardEq hN).symm
  refine ⟨N, fun i => (sOf (enum i).1.1 (enum i).1.2).app ⊤ (Scheme.Modules.toUnitSection ⊤ 1),
    fun i => W (enum i).1, ?_, fun i => ?_⟩
  · rw [eq_top_iff]
    rintro x -
    have hx := hF (Set.mem_univ x)
    simp only [Set.mem_iUnion] at hx
    obtain ⟨u, hu, hxu⟩ := hx
    exact Opens.mem_iSup.2 ⟨enum.symm ⟨u, hu⟩, by simpa using hxu⟩
  · exact hL2.isFrameOn_app_of_disjoint_support_zeroSchemeIdeal _ _ disjoint_compl_left

end L3Sol

namespace FramesTwoSol

theorem geometricallyConnected_of_geometricallyIntegral {X Y : Scheme.{u}} (f : X ⟶ Y) [GeometricallyIntegral f] :
    GeometricallyConnected f := by
  have h : geometrically (IrreducibleSpace ·) f := by
    rw [← GeometricallyIrreducible.eq_geometrically]; infer_instance
  refine ⟨fun K _ y Z fst snd hp => ?_⟩
  have : IrreducibleSpace Z := h y fst snd hp
  infer_instance

theorem bijective_app {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (W : X.Opens) :
    Function.Bijective (e.hom.app W) := by
  have h1 : ∀ x, e.inv.app W (e.hom.app W x) = x := fun x => by
    change (e.hom.app W ≫ e.inv.app W) x = x
    rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app]; rfl
  have h2 : ∀ y, e.hom.app W (e.inv.app W y) = y := fun y => by
    change (e.inv.app W ≫ e.hom.app W) y = y
    rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl
  exact Function.bijective_iff_has_inverse.mpr ⟨e.inv.app W, h1, h2⟩

theorem isFrameOn_app_of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) {U : X.Opens} (s : Γ(M, U))
    (V : X.Opens) (hs : Scheme.Modules.IsFrameOn s V) :
    Scheme.Modules.IsFrameOn (e.hom.app U s) V := by
  intro W hWU hWV
  have hnat : N.presheaf.map (homOfLE hWU).op (e.hom.app U s) =
      e.hom.app W (M.presheaf.map (homOfLE hWU).op s) := by
    have := e.hom.mapPresheaf.naturality (homOfLE hWU).op
    simpa [Scheme.Modules.mapPresheaf_app] using (congrArg (fun φ => φ s) this).symm
  have hfun : (fun g : Γ(X, W) => g • N.presheaf.map (homOfLE hWU).op (e.hom.app U s)) =
      (e.hom.app W) ∘ (fun g : Γ(X, W) => g • M.presheaf.map (homOfLE hWU).op s) := by
    funext g
    simp only [Function.comp, hnat, Scheme.Modules.Hom.app_smul]
  rw [hfun]
  exact (bijective_app e W).comp (hs hWU hWV)

theorem exists_unitHom_ne_zero {X : Scheme.{0}} (M : X.Modules) (m : Γ(M, ⊤)) (hm : m ≠ 0) :
    ∃ θ : 𝟙_ X.Modules ⟶ M, θ ≠ 0 := by

  let s : M.sections := PresheafOfModules.sectionsMk (fun U => M.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op m)
    (fun U V i => by
      change M.presheaf.map i (M.presheaf.map (homOfLE _).op m) = M.presheaf.map (homOfLE _).op m
      rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
      rfl)
  refine ⟨(SheafOfModules.unitHomEquiv M).symm s, fun h => hm ?_⟩

  have hl : s.val (Opposite.op ⊤) = m := by
    change M.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op m = m
    have : (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)) = 𝟙 _ := Subsingleton.elim _ _
    rw [this]
    simp
  have e1 : s = (SheafOfModules.unitHomEquiv M) ((SheafOfModules.unitHomEquiv M).symm s) :=
    (Equiv.apply_symm_apply _ _).symm
  rw [h] at e1
  have e2 := congrArg (fun t : SheafOfModules.sections M => t.val (Opposite.op ⊤)) e1
  have e3 : ((SheafOfModules.unitHomEquiv M) (0 : 𝟙_ X.Modules ⟶ M)).val (Opposite.op ⊤) =
      ((0 : 𝟙_ X.Modules ⟶ M).val.app (Opposite.op ⊤)) (1 : X.ringCatSheaf.val.obj (Opposite.op ⊤)) :=
    SheafOfModules.unitHomEquiv_apply_coe _ _ _
  rw [← hl]
  refine (e2.trans e3).trans ?_
  rfl

end FramesTwoSol

open L3Sol FramesTwoSol in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓜, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓜, ⊤))
    (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓜 ⊗ 𝓜) :
    ∃ (N : ℕ) (σ : Fin (N + 1) → Γ(𝓝, ⊤)) (U : Fin (N + 1) → A.Opens),
      iSup U = ⊤ ∧ ∀ i, Scheme.Modules.IsFrameOn (σ i) (U i) := by
  have : IsProper f := hA.proper
  have : IsIntegral A := hA.isIntegral_of_field
  have : GeometricallyIntegral f := hA.geometricallyIntegral
  let : GrpObj (Over.mk f) := L.grpObjOverMk
  have : IsProper (Over.mk f : Over (Spec (CommRingCat.of k))).hom := ‹IsProper f›
  have : GeometricallyIntegral (Over.mk f : Over (Spec (CommRingCat.of k))).hom := ‹GeometricallyIntegral f›
  have : IsCommMonObj (Over.mk f) := isCommMonObj_of_isProper_of_geometricallyIntegral (Over.mk f)
  have hgc : GeometricallyConnected f := geometricallyConnected_of_geometricallyIntegral f
  have hsq := fun x y =>
    AlgebraicGeometry.Scheme.Modules.forall_nonempty_pullback_translate_tensor_iso_monoidalV2 k f hA.smooth hA.proper hgc 𝓜 h𝓜 x y
  obtain ⟨m, hm⟩ : ∃ m : Γ(𝓜, ⊤), m ≠ 0 := by
    let : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
    let : Module k Γ(𝓜, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
    have : Nontrivial Γ(𝓜, ⊤) := Module.nontrivial_of_finrank_pos hpos
    exact exists_ne 0
  obtain ⟨θ, hθ⟩ := exists_unitHom_ne_zero 𝓜 m hm
  obtain ⟨N, σ, U, hU, hfr⟩ := pairFrames f 𝓜 h𝓜 hsq θ hθ
  exact ⟨N, fun i => e.inv.app ⊤ (σ i), U, hU, fun i => isFrameOn_app_of_iso e.symm (σ i) (U i) (hfr i)⟩

end frames_two
end S_AlgebraicGeometry_Polarisation_exists_isFrameOn_iSup_eq_top_of_iso_tensor_self_of_finrank_pos
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.exists_isFrameOn_iSup_eq_top_of_iso_tensor_self_of_finrank_pos
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓜, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓜, ⊤))
    (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓜 ⊗ 𝓜) :
    ∃ (N : ℕ) (σ : Fin (N + 1) → Γ(𝓝, ⊤)) (U : Fin (N + 1) → A.Opens),
      iSup U = ⊤ ∧ ∀ i, Scheme.Modules.IsFrameOn (σ i) (U i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_exists_isFrameOn_iSup_eq_top_of_iso_tensor_self_of_finrank_pos.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_exists_isFrameOn_iSup_eq_top_of_iso_tensor_tensor_of_finrank_pos


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation TopologicalSpace"

open scoped CategoryTheory.MonObj

universe u

namespace CubeFramesSol

theorem geometricallyConnected_of_geometricallyIntegral {X Y : Scheme.{u}} (f : X ⟶ Y) [GeometricallyIntegral f] :
    GeometricallyConnected f := by
  have h : geometrically (IrreducibleSpace ·) f := by
    rw [← GeometricallyIrreducible.eq_geometrically]; infer_instance
  refine ⟨fun K _ y Z fst snd hp => ?_⟩
  have : IrreducibleSpace Z := h y fst snd hp
  infer_instance

theorem bijective_app {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (W : X.Opens) :
    Function.Bijective (e.hom.app W) := by
  have h1 : ∀ x, e.inv.app W (e.hom.app W x) = x := fun x => by
    change (e.hom.app W ≫ e.inv.app W) x = x
    rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app]; rfl
  have h2 : ∀ y, e.hom.app W (e.inv.app W y) = y := fun y => by
    change (e.inv.app W ≫ e.hom.app W) y = y
    rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl
  exact Function.bijective_iff_has_inverse.mpr ⟨e.inv.app W, h1, h2⟩

theorem isFrameOn_app_of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) {U : X.Opens} (s : Γ(M, U))
    (V : X.Opens) (hs : Scheme.Modules.IsFrameOn s V) :
    Scheme.Modules.IsFrameOn (e.hom.app U s) V := by
  intro W hWU hWV
  have hnat : N.presheaf.map (homOfLE hWU).op (e.hom.app U s) =
      e.hom.app W (M.presheaf.map (homOfLE hWU).op s) := by
    have := e.hom.mapPresheaf.naturality (homOfLE hWU).op
    simpa [Scheme.Modules.mapPresheaf_app] using (congrArg (fun φ => φ s) this).symm
  have hfun : (fun g : Γ(X, W) => g • N.presheaf.map (homOfLE hWU).op (e.hom.app U s)) =
      (e.hom.app W) ∘ (fun g : Γ(X, W) => g • M.presheaf.map (homOfLE hWU).op s) := by
    funext g
    simp only [Function.comp, hnat, Scheme.Modules.Hom.app_smul]
  rw [hfun]
  exact (bijective_app e W).comp (hs hWU hWV)

theorem exists_unitHom_ne_zero {X : Scheme.{0}} (M : X.Modules) (m : Γ(M, ⊤)) (hm : m ≠ 0) :
    ∃ θ : 𝟙_ X.Modules ⟶ M, θ ≠ 0 := by

  let s : M.sections := PresheafOfModules.sectionsMk (fun U => M.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op m)
    (fun U V i => by
      change M.presheaf.map i (M.presheaf.map (homOfLE _).op m) = M.presheaf.map (homOfLE _).op m
      rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
      rfl)
  refine ⟨(SheafOfModules.unitHomEquiv M).symm s, fun h => hm ?_⟩

  have hl : s.val (Opposite.op ⊤) = m := by
    change M.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op m = m
    have : (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)) = 𝟙 _ := Subsingleton.elim _ _
    rw [this]
    simp
  have e1 : s = (SheafOfModules.unitHomEquiv M) ((SheafOfModules.unitHomEquiv M).symm s) :=
    (Equiv.apply_symm_apply _ _).symm
  rw [h] at e1
  have e2 := congrArg (fun t : SheafOfModules.sections M => t.val (Opposite.op ⊤)) e1
  have e3 : ((SheafOfModules.unitHomEquiv M) (0 : 𝟙_ X.Modules ⟶ M)).val (Opposite.op ⊤) =
      ((0 : 𝟙_ X.Modules ⟶ M).val.app (Opposite.op ⊤)) (1 : X.ringCatSheaf.val.obj (Opposite.op ⊤)) :=
    SheafOfModules.unitHomEquiv_apply_coe _ _ _
  rw [← hl]
  refine (e2.trans e3).trans ?_
  rfl

end CubeFramesSol

open CubeFramesSol in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓜, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓜, ⊤))
    (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓜 ⊗ 𝓜 ⊗ 𝓜) :
    ∃ (N : ℕ) (σ : Fin (N + 1) → Γ(𝓝, ⊤)) (U : Fin (N + 1) → A.Opens),
      iSup U = ⊤ ∧ ∀ i, Scheme.Modules.IsFrameOn (σ i) (U i) := by

  have : IsProper f := hA.proper
  have : IsIntegral A := hA.isIntegral_of_field
  have : GeometricallyIntegral f := hA.geometricallyIntegral
  let : GrpObj (Over.mk f) := L.grpObjOverMk
  have : IsProper (Over.mk f : Over (Spec (CommRingCat.of k))).hom := ‹IsProper f›
  have : GeometricallyIntegral (Over.mk f : Over (Spec (CommRingCat.of k))).hom := ‹GeometricallyIntegral f›
  have : IsCommMonObj (Over.mk f) := isCommMonObj_of_isProper_of_geometricallyIntegral (Over.mk f)
  have hgc : GeometricallyConnected f := geometricallyConnected_of_geometricallyIntegral f

  have hsq := fun x y =>
    AlgebraicGeometry.Scheme.Modules.forall_nonempty_pullback_translate_tensor_iso_monoidalV2 k f hA.smooth hA.proper hgc 𝓜 h𝓜 x y

  obtain ⟨m, hm⟩ : ∃ m : Γ(𝓜, ⊤), m ≠ 0 := by
    let : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
    let : Module k Γ(𝓜, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
    have : Nontrivial Γ(𝓜, ⊤) := Module.nontrivial_of_finrank_pos hpos
    exact exists_ne 0
  obtain ⟨θ, hθ⟩ := exists_unitHom_ne_zero 𝓜 m hm

  obtain ⟨N, σ, U, hU, hfr⟩ :=
    AlgebraicGeometry.Scheme.Modules.exists_isFrameOn_tensorPow_three_of_forall_nonempty_pullback_tensor_iso_monoidalV2 k f 𝓜 h𝓜 hsq θ hθ

  let e3 : 𝓜.tensorPow 3 ≅ 𝓝 :=
    ((α_ 𝓜 𝓜 𝓜).symm ≪≫ whiskerRightIso (whiskerRightIso (λ_ 𝓜).symm 𝓜) 𝓜).symm ≪≫ e.symm
  exact ⟨N, fun i => e3.hom.app ⊤ (σ i), U, hU, fun i => isFrameOn_app_of_iso e3 (σ i) (U i) (hfr i)⟩
end S_AlgebraicGeometry_Polarisation_exists_isFrameOn_iSup_eq_top_of_iso_tensor_tensor_of_finrank_pos
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.exists_isFrameOn_iSup_eq_top_of_iso_tensor_tensor_of_finrank_pos
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓜, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓜, ⊤))
    (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓜 ⊗ 𝓜 ⊗ 𝓜) :
    ∃ (N : ℕ) (σ : Fin (N + 1) → Γ(𝓝, ⊤)) (U : Fin (N + 1) → A.Opens),
      iSup U = ⊤ ∧ ∀ i, Scheme.Modules.IsFrameOn (σ i) (U i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_exists_isFrameOn_iSup_eq_top_of_iso_tensor_tensor_of_finrank_pos.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_exists_isFrameOn_iSup_eq_top_of_iso_tensorPow_of_finrank_pos


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation TopologicalSpace"

namespace FramesPowSol

def Frames {X : Scheme.{0}} (P : X.Modules) : Prop :=
  ∃ (N : ℕ) (σ : Fin (N + 1) → Γ(P, ⊤)) (U : Fin (N + 1) → X.Opens), iSup U = ⊤ ∧ ∀ i, Scheme.Modules.IsFrameOn (σ i) (U i)

theorem frames_of_iso {X : Scheme.{0}} {P Q : X.Modules} (e : P ≅ Q) (h : Frames P) : Frames Q := by
  obtain ⟨N, σ, U, hU, hfr⟩ := h
  exact ⟨N, fun i => e.hom.app ⊤ (σ i), U, hU, fun i => (hfr i).map_iso e⟩

theorem isFrameOn_mono {X : Scheme.{0}} {P : X.Modules} {U : X.Opens} {s : Γ(P, U)} {V V' : X.Opens}
    (h : Scheme.Modules.IsFrameOn s V) (hle : V' ≤ V) : Scheme.Modules.IsFrameOn s V' :=
  fun _ hWU hWV' => h hWU (hWV'.trans hle)

theorem frames_tensor {X : Scheme.{0}} {P Q : X.Modules} (hP : Frames P) (hQ : Frames Q) : Frames (P ⊗ Q) := by
  classical
  obtain ⟨N₁, σ, U, hU, hσ⟩ := hP
  obtain ⟨N₂, τ, V, hV, hτ⟩ := hQ

  obtain ⟨N, hN⟩ : ∃ N, (N₁ + 1) * (N₂ + 1) = N + 1 :=
    ⟨(N₁ + 1) * (N₂ + 1) - 1, (Nat.succ_pred_eq_of_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))).symm⟩
  let ε : Fin (N + 1) ≃ Fin (N₁ + 1) × Fin (N₂ + 1) := (finCongr hN.symm).trans finProdFinEquiv.symm
  let idx : Fin (N + 1) → Fin (N₁ + 1) × Fin (N₂ + 1) := ε
  refine ⟨N, fun i => Scheme.Modules.tensorSections (σ (idx i).1) (τ (idx i).2), fun i => U (idx i).1 ⊓ V (idx i).2, ?_, ?_⟩
  · rw [eq_top_iff]
    rintro x -
    have hxU : x ∈ (iSup U : X.Opens) := by rw [hU]; trivial
    have hxV : x ∈ (iSup V : X.Opens) := by rw [hV]; trivial
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hxU
    obtain ⟨b, hb⟩ := Opens.mem_iSup.mp hxV
    refine Opens.mem_iSup.mpr ⟨ε.symm (a, b), ?_⟩
    have : idx (ε.symm (a, b)) = (a, b) := Equiv.apply_symm_apply ε (a, b)
    rw [this]
    exact ⟨ha, hb⟩
  · intro i
    exact (isFrameOn_mono (hσ (idx i).1) inf_le_left).tensorSections_monoidalV2
      (isFrameOn_mono (hτ (idx i).2) inf_le_right)

end FramesPowSol

open FramesPowSol in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓜, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓜, ⊤))
    (n : ℕ) (hn : 2 ≤ n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓜.tensorPow n) :
    ∃ (N : ℕ) (σ : Fin (N + 1) → Γ(𝓝, ⊤)) (U : Fin (N + 1) → A.Opens),
      iSup U = ⊤ ∧ ∀ i, Scheme.Modules.IsFrameOn (σ i) (U i) := by

  have h2 : Frames (𝓜.tensorPow 2) :=
    AlgebraicGeometry.Polarisation.exists_isFrameOn_iSup_eq_top_of_iso_tensor_self_of_finrank_pos k f L hc hA 𝓜 h𝓜 hpos _
      (whiskerRightIso (λ_ 𝓜) 𝓜)
  have h3 : Frames (𝓜.tensorPow 3) :=
    AlgebraicGeometry.Polarisation.exists_isFrameOn_iSup_eq_top_of_iso_tensor_tensor_of_finrank_pos k f L hc hA 𝓜 h𝓜 hpos _
      (whiskerRightIso (whiskerRightIso (λ_ 𝓜) 𝓜) 𝓜 ≪≫ α_ 𝓜 𝓜 𝓜)

  have key : ∀ m : ℕ, Frames (𝓜.tensorPow (m + 2)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      match m with
      | 0 => exact h2
      | 1 => exact h3
      | m' + 2 =>

        have hm : Frames (𝓜.tensorPow (m' + 2)) := ih m' (by omega)
        have hprod := frames_tensor hm h2
        refine frames_of_iso ?_ hprod

        exact whiskerLeftIso _ (whiskerRightIso (λ_ 𝓜) 𝓜) ≪≫ (α_ _ 𝓜 𝓜).symm
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact frames_of_iso e.symm (key m)
end S_AlgebraicGeometry_Polarisation_exists_isFrameOn_iSup_eq_top_of_iso_tensorPow_of_finrank_pos
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.exists_isFrameOn_iSup_eq_top_of_iso_tensorPow_of_finrank_pos
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓜, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓜, ⊤))
    (n : ℕ) (hn : 2 ≤ n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓜.tensorPow n) :
    ∃ (N : ℕ) (σ : Fin (N + 1) → Γ(𝓝, ⊤)) (U : Fin (N + 1) → A.Opens),
      iSup U = ⊤ ∧ ∀ i, Scheme.Modules.IsFrameOn (σ i) (U i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_exists_isFrameOn_iSup_eq_top_of_iso_tensorPow_of_finrank_pos.solution
end

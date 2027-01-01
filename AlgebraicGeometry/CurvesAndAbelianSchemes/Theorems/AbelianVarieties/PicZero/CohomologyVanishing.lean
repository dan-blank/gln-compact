import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.Kunneth
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.ShearIsIso
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.TensorUnitEquiv
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.GlobalSectionsEquivH0
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.PicZeroNoSections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.TensorUnit
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GlobalFunctions.JacobianCechRankOfStructureSheaf
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.EquivOfIso
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_addMor_iso_tensor_of_mumfordBundle_iso_unit


universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace AdditionPullbackTensor

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

noncomputable def μIso (X₁ X₂ Y₁ Y₂ : C) : (X₁ ⊗ X₂) ⊗ (Y₁ ⊗ Y₂) ≅ (X₁ ⊗ Y₁) ⊗ (X₂ ⊗ Y₂) :=
  (α_ X₁ X₂ (Y₁ ⊗ Y₂)) ≪≫
    whiskerLeftIso X₁ ((α_ X₂ Y₁ Y₂).symm ≪≫ whiskerRightIso (β_ X₂ Y₁) Y₂ ≪≫ α_ Y₁ X₂ Y₂) ≪≫
      (α_ X₁ Y₁ (X₂ ⊗ Y₂)).symm

noncomputable def cancelIso {X D₁ D₂ N₁ N₂ : C} (h : X ⊗ (D₁ ⊗ D₂) ≅ 𝟙_ C) (e₁ : N₁ ⊗ D₁ ≅ 𝟙_ C) (e₂ : N₂ ⊗ D₂ ≅ 𝟙_ C) :
    X ≅ N₁ ⊗ N₂ :=

  (ρ_ X).symm ≪≫
    whiskerLeftIso X ((λ_ (𝟙_ C)).symm ≪≫ (tensorIso e₁ e₂).symm ≪≫ (μIso N₁ N₂ D₁ D₂).symm ≪≫ β_ (N₁ ⊗ N₂) (D₁ ⊗ D₂)) ≪≫
      (α_ X (D₁ ⊗ D₂) (N₁ ⊗ N₂)).symm ≪≫ whiskerRightIso h (N₁ ⊗ N₂) ≪≫ λ_ (N₁ ⊗ N₂)

end AdditionPullbackTensor

open AdditionPullbackTensor in
theorem solution
    {S : Type u} [CommRing S] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    (hΛ : Nonempty (mumfordBundle f L M ≅ 𝟙_ ((pullback f f).Modules))) :
    Nonempty ((Scheme.Modules.pullback (addMor f L)).obj M ≅
      (Scheme.Modules.pullback (pullback.fst f f)).obj M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj M) := by
  classical
  obtain ⟨hΛ⟩ := hΛ

  obtain ⟨-, ⟨eM⟩⟩ := AlgebraicGeometry.Scheme.Modules.IsInvertible.dual_monoidalV2 hM
  have eP : ∀ {B : Scheme.{u}} (g : B ⟶ A),
      Nonempty ((Scheme.Modules.pullback g).obj M ⊗ (Scheme.Modules.pullback g).obj (Scheme.Modules.dual M) ≅ 𝟙_ B.Modules) :=
    fun g => ⟨(Scheme.Modules.pullbackTensorObjIso g M (Scheme.Modules.dual M)).symm ≪≫
      (Scheme.Modules.pullback g).mapIso eM ≪≫ Scheme.Modules.pullbackTensorUnitObjIso g⟩
  obtain ⟨e₁⟩ := eP (pullback.fst f f)
  obtain ⟨e₂⟩ := eP (pullback.snd f f)

  have hΛ' : (Scheme.Modules.pullback (addMor f L)).obj M ⊗
      ((Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual M) ⊗
        (Scheme.Modules.pullback (pullback.snd f f)).obj (Scheme.Modules.dual M)) ≅ 𝟙_ _ := hΛ
  exact ⟨cancelIso hΛ' e₁ e₂⟩
end S_AlgebraicGeometry_Polarisation_nonempty_pullback_addMor_iso_tensor_of_mumfordBundle_iso_unit
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry GoodReductionJacobian AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.nonempty_pullback_addMor_iso_tensor_of_mumfordBundle_iso_unit
    {S : Type u} [CommRing S] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    (hΛ : Nonempty (mumfordBundle f L M ≅ 𝟙_ ((pullback f f).Modules))) :
    Nonempty ((Scheme.Modules.pullback (addMor f L)).obj M ≅
      (Scheme.Modules.pullback (pullback.fst f f)).obj M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj M) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_addMor_iso_tensor_of_mumfordBundle_iso_unit.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_H0_eq_bot_and_subsingleton_HSucc_of_inPicZero_of_not_iso_unit


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

set_option maxHeartbeats 1600000

namespace PicZeroAcyclicity

p2m_open "AlgebraicGeometry.OModulePresheaf~zero"

theorem dims_eq_zero_of_kunneth (h h' : ℕ → ℕ) (h'0 : 1 ≤ h' 0) (h0 : h 0 = 0)
    (hK : ∀ n, ∑ i ∈ Finset.range (n + 1), h' i * h (n - i) = ∑ i ∈ Finset.range (n + 1), h i * h (n - i)) :
    ∀ n, h n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h0
    have hR : ∑ i ∈ Finset.range (n + 1), h i * h (n - i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rcases lt_or_ge i n with hlt | hge
      · rw [ih i hlt, zero_mul]
      · have : i = n := by omega
        subst this
        rw [Nat.sub_self, h0, mul_zero]
    have hL : h' 0 * h n ≤ ∑ i ∈ Finset.range (n + 1), h' i * h (n - i) := by
      have := Finset.single_le_sum (f := fun i => h' i * h (n - i)) (fun i _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.succ_pos n))
      simpa using this
    rw [hK n, hR] at hL
    have : h n ≤ h' 0 * h n := Nat.le_mul_of_pos_left _ h'0
    omega

theorem nonempty_orderedAffineCover (X : Scheme.{0}) [CompactSpace X] : Nonempty X.OrderedAffineCover := by
  classical
  let 𝒱 := X.affineCover.finiteSubcover
  let : LinearOrder 𝒱.I₀ := LinearOrder.lift' (Fintype.equivFin 𝒱.I₀) (Fintype.equivFin 𝒱.I₀).injective
  exact ⟨Scheme.OrderedAffineCover.mk (ι := 𝒱.I₀) (U := fun j => (𝒱.f j).opensRange)
    (isAffineOpen := fun j => isAffineOpen_opensRange (𝒱.f j)) (iSup_eq_top := 𝒱.iSup_opensRange)⟩

end PicZeroAcyclicity

open PicZeroAcyclicity in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (M : A.Modules) (hM : InPicZero f L M) (hM1 : ¬ Nonempty (M ≅ 𝟙_ (A.Modules))) (𝒰 : A.OrderedAffineCover) :
    (OModulePresheaf.ofModules f M).H0 𝒰 = ⊥ ∧ ∀ i : ℕ, Subsingleton ((OModulePresheaf.ofModules f M).HSucc 𝒰 i) := by
  classical

  have hP : IsProper f := hA.proper
  have hMinv : Scheme.Modules.IsInvertible M := hM.1
  have h1inv : Scheme.Modules.IsInvertible (𝟙_ A.Modules) := (inPicZero_tensorUnit k f L).1

  have hΛ := (inPicZero_iff_nonempty_mumfordBundle_iso_unit k f L hc hA M hMinv).mp hM
  obtain ⟨eμ⟩ := nonempty_pullback_addMor_iso_tensor_of_mumfordBundle_iso_unit f L M hMinv hΛ

  have : CompactSpace ↑(pullback f f) := by
    have : QuasiCompact (pullback.fst f f ≫ f) := inferInstance
    exact QuasiCompact.compactSpace_of_compactSpace (pullback.fst f f ≫ f)
  obtain ⟨𝔚⟩ := nonempty_orderedAffineCover (pullback f f)

  have KD1 := OModulePresheaf.cechFinrank_tensor_pullback_eq_sum_mul_of_isProper f f (𝟙_ A.Modules) h1inv M hMinv 𝒰 𝒰 𝔚
  have KD2 := OModulePresheaf.cechFinrank_tensor_pullback_eq_sum_mul_of_isProper f f M hMinv M hMinv 𝒰 𝒰 𝔚

  set Φ := pullback.lift (pullback.fst f f) (addMor f L) (addMor_over f L).symm with hΦ
  have : IsIso Φ := isIso_lift_fst_addMor f L
  have : IsSeparated (pullback.fst f f ≫ f) := inferInstance
  have hΦfst : Φ ≫ pullback.fst f f = pullback.fst f f := pullback.lift_fst _ _ _
  have hΦsnd : Φ ≫ pullback.snd f f = addMor f L := pullback.lift_snd _ _ _
  have AI := fun n => OModulePresheaf.cechFinrank_ofModules_pullback_eq_of_isIso (pullback.fst f f ≫ f) Φ
    ((Scheme.Modules.pullback (pullback.snd f f)).obj M) (hMinv.pullback _) 𝔚 𝔚 n

  have eΦ : (Scheme.Modules.pullback Φ).obj ((Scheme.Modules.pullback (pullback.snd f f)).obj M) ≅
      (Scheme.Modules.pullback (addMor f L)).obj M :=
    ((Scheme.Modules.pullbackComp Φ (pullback.snd f f)).app M) ≪≫ (Scheme.Modules.pullbackCongr hΦsnd).app M
  have e1 : (Scheme.Modules.pullback (pullback.fst f f)).obj (𝟙_ A.Modules) ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj M ≅
      (Scheme.Modules.pullback (pullback.snd f f)).obj M :=
    (whiskerRightIso (Scheme.Modules.pullbackTensorUnitObjIso (pullback.fst f f)) _) ≪≫ λ_ _

  set h : ℕ → ℕ := fun n => (OModulePresheaf.ofModules f M).cechFinrank 𝒰 n with hh
  set h' : ℕ → ℕ := fun n => (OModulePresheaf.ofModules f (𝟙_ A.Modules)).cechFinrank 𝒰 n with hh'

  have hK : ∀ n, ∑ i ∈ Finset.range (n + 1), h' i * h (n - i) = ∑ i ∈ Finset.range (n + 1), h i * h (n - i) := by
    intro n
    have hπ : Φ ≫ (pullback.fst f f ≫ f) = pullback.fst f f ≫ f := by rw [← Category.assoc, hΦfst]

    have a1 := KD1 n
    have a2 : (OModulePresheaf.ofModules (pullback.fst f f ≫ f)
        ((Scheme.Modules.pullback (pullback.fst f f)).obj (𝟙_ A.Modules) ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj M)).cechFinrank 𝔚 n =
        (OModulePresheaf.ofModules (pullback.fst f f ≫ f) ((Scheme.Modules.pullback (pullback.snd f f)).obj M)).cechFinrank 𝔚 n := by
      obtain ⟨⟨q0⟩, qS, -⟩ := OModulePresheaf.nonempty_cechEquiv_ofModules_of_iso (pullback.fst f f ≫ f) e1 𝔚
      cases n with
      | zero => rw [OModulePresheaf.cechFinrank_zero, OModulePresheaf.cechFinrank_zero]; exact q0.finrank_eq
      | succ i => rw [OModulePresheaf.cechFinrank_succ, OModulePresheaf.cechFinrank_succ]; obtain ⟨q⟩ := qS i; exact q.finrank_eq

    have a3 := AI n
    have a4 : (OModulePresheaf.ofModules (Φ ≫ (pullback.fst f f ≫ f))
        ((Scheme.Modules.pullback Φ).obj ((Scheme.Modules.pullback (pullback.snd f f)).obj M))).cechFinrank 𝔚 n =
        (OModulePresheaf.ofModules (pullback.fst f f ≫ f)
          ((Scheme.Modules.pullback (pullback.fst f f)).obj M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj M)).cechFinrank 𝔚 n := by
      rw [hπ]
      obtain ⟨⟨q0⟩, qS, -⟩ := OModulePresheaf.nonempty_cechEquiv_ofModules_of_iso (pullback.fst f f ≫ f) (eΦ ≪≫ eμ) 𝔚
      cases n with
      | zero => rw [OModulePresheaf.cechFinrank_zero, OModulePresheaf.cechFinrank_zero]; exact q0.finrank_eq
      | succ i => rw [OModulePresheaf.cechFinrank_succ, OModulePresheaf.cechFinrank_succ]; obtain ⟨q⟩ := qS i; exact q.finrank_eq
    have a5 := KD2 n
    simp only [hh, hh']
    rw [← a1, a2, ← a3, a4, a5]

  have h'0 : 1 ≤ h' 0 := by
    simp only [hh']
    obtain ⟨⟨u0⟩, -⟩ := OModulePresheaf.nonempty_cechEquiv_ofModules_tensorUnit_unit f 𝒰
    rw [OModulePresheaf.cechFinrank_zero, u0.finrank_eq, ← OModulePresheaf.cechFinrank_zero,
      GoodReductionJacobian.AbelianSchemePropertyBundle.cechFinrank_unit_zero_eq_one k f hA 𝒰]
  have h0 : h 0 = 0 := by
    simp only [hh]
    have := subsingleton_sections_of_inPicZero_of_not_iso_unit k f L hc hA M hM hM1
    let := Scheme.TwoAffineOpenCover.moduleSectionsOfHom f M ⊤
    obtain ⟨s0⟩ := OModulePresheaf.nonempty_sections_top_equiv_H0_ofModules f M 𝒰
    rw [OModulePresheaf.cechFinrank_zero, ← s0.finrank_eq]
    exact Module.finrank_zero_of_subsingleton
  have hzero := dims_eq_zero_of_kunneth h h' h'0 h0 hK

  have hfin : (OModulePresheaf.ofModules f M).CechFinite 𝒰 :=
    OModulePresheaf.cechFinite_ofModules_of_locallyTrivial f M hMinv.exists_trivialization 𝒰
  refine ⟨?_, fun i => ?_⟩
  · have := hfin.1
    have := hzero 0
    simp only [hh, OModulePresheaf.cechFinrank_zero] at this
    have hs : Subsingleton ((OModulePresheaf.ofModules f M).H0 𝒰) := Module.finrank_zero_iff.mp this
    exact (Submodule.eq_bot_iff _).mpr fun x hx =>
      congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : (OModulePresheaf.ofModules f M).H0 𝒰) ⟨0, Submodule.zero_mem _⟩)
  · have := hfin.2 i
    have := hzero (i + 1)
    simp only [hh, OModulePresheaf.cechFinrank_succ] at this
    exact Module.finrank_zero_iff.mp this
end S_AlgebraicGeometry_Polarisation_H0_eq_bot_and_subsingleton_HSucc_of_inPicZero_of_not_iso_unit
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.H0_eq_bot_and_subsingleton_HSucc_of_inPicZero_of_not_iso_unit
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (M : A.Modules) (hM : InPicZero f L M) (hM1 : ¬ Nonempty (M ≅ 𝟙_ (A.Modules))) (𝒰 : A.OrderedAffineCover) :
    (OModulePresheaf.ofModules f M).H0 𝒰 = ⊥ ∧ ∀ i : ℕ, Subsingleton ((OModulePresheaf.ofModules f M).HSucc 𝒰 i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_H0_eq_bot_and_subsingleton_HSucc_of_inPicZero_of_not_iso_unit.solution
end

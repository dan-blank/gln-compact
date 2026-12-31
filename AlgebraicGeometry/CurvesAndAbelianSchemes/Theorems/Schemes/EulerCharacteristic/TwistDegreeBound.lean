import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.Additivity
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasicoherentPresheaves.ExactSequenceTensorFlat
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.PushforwardStructureSheafCoherent
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.BijectiveHomEquiv
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheaf.FunctionFieldPresentation
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheaf.IdealSheafTensorPresentation
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafSections.AffineBaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.AffineSectionsTensor
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.Proper
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.TensorCoherent
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.KernelQuasicoherent
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.KernelCoherent
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.FrameOffSupport
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.ExistsFrame
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Polynomials.ForwardDifferencePolynomialCriterion
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.DevissageInduction
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianReducedClosedSubgroup
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.TensorPowerPolynomialMonoidal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.TwistPolynomial
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq_of_not_subset_support_zeroSchemeIdeal
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg
attribute [-instance] ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry TopologicalSpace Opposite"
open scoped TensorProduct

namespace SectionTwistStep

open AlgebraicGeometry.OModulePresheaf

section SupportBot

variable {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) (K : V.OrderedAffineCover)

theorem eulerChar_eq_zero_of_supportedIn_bot [IsSeparated π] (F : OModulePresheaf π) (hF : F.SupportedIn ⊥) :
    F.eulerChar K = 0 := by
  have hsub : ∀ U : V.affineOpens, Subsingleton (F.obj U.1) := fun U =>
    hF U (by rw [Closeds.coe_bot, Set.inter_empty])
  have hco : ∀ i, Subsingleton (F.cochain K i) := fun i => by
    have : ∀ s : K.Idx i, Subsingleton (F.obj (K.inter s)) := fun s => hsub (K.affineInter π s)
    infer_instance
  have hrk : ∀ i, F.cechFinrank K i = 0 := by
    intro i
    cases i with
    | zero =>
      have := hco 0
      rw [cechFinrank_zero]
      exact Module.finrank_zero_of_subsingleton
    | succ j =>
      have := hco (j + 1)
      have : Subsingleton (F.HSucc K j) := (Submodule.Quotient.mk_surjective _).subsingleton
      rw [cechFinrank_succ]
      exact Module.finrank_zero_of_subsingleton
  rw [eulerChar_def]
  exact Finset.sum_eq_zero fun i _ => by rw [hrk i, Nat.cast_zero, mul_zero]

theorem notMem_support_of_ideal_eq_top {X : Scheme.{u}} (I : X.IdealSheafData) (O : X.affineOpens) {z : X}
    (hz : z ∈ O.1) (h : I.ideal O = ⊤) : z ∉ I.support := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hz, h, Submodule.top_coe, Scheme.zeroLocus_univ]
  exact fun h' => h' hz

end SupportBot

section Section

variable {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) (Z₀ : Closeds V)
variable (L : V.Modules) (hLi : Scheme.Modules.IsInvertible L)

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq.EulerCharacteristicTwistStep (subschemeSectionsAlgebra)
attribute [local instance] subschemeSectionsAlgebra

noncomputable abbrev sU (s₀ : Γ(L, ⊤)) (U : V.Opens) : Γ(L, U) := L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s₀

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq.EulerCharacteristicTwistStep (M eta)
open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_isReduced_range_eq_of_isClosed_of_mul_mem.GoodReductionJacobian.RelativeGroupLaw.ClosedSubmonoidC2 (redSub redι)
theorem bijective_smul_eta (s₀ : Γ(L, ⊤)) (U : V.affineOpens) (hfr : Scheme.Modules.IsFrameOn s₀ U.1)
    (β : Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1) ⊗[Γ(V, U.1)] Γ(L, U.1) ≃ₗ[Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1)] Γ(M Z₀ L, redι Z₀ ⁻¹ᵁ U.1))
    (hβ : ∀ y : Γ(L, U.1), β (1 ⊗ₜ y) = eta Z₀ L U.1 y) :
    Function.Bijective fun b : Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1) => b • eta Z₀ L U.1 (sU L s₀ U.1) := by
  have hb : Function.Bijective fun g : Γ(V, U.1) => g • sU L s₀ U.1 := hfr.bijective le_top le_rfl
  let θ : Γ(V, U.1) ≃ₗ[Γ(V, U.1)] Γ(L, U.1) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(V, U.1) Γ(L, U.1) (sU L s₀ U.1)) hb
  let Λ : Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1) ≃ₗ[Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1)] Γ(M Z₀ L, redι Z₀ ⁻¹ᵁ U.1) :=
    (TensorProduct.AlgebraTensorModule.rid Γ(V, U.1) Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1) Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1)).symm ≪≫ₗ
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _) θ ≪≫ₗ β
  have hΛ : ∀ b, Λ b = b • eta Z₀ L U.1 (sU L s₀ U.1) := by
    intro b
    show β (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _) θ
      ((TensorProduct.AlgebraTensorModule.rid Γ(V, U.1) Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1) Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1)).symm b)) = _
    rw [TensorProduct.AlgebraTensorModule.rid_symm_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
      LinearEquiv.refl_apply, LinearEquiv.ofBijective_apply, LinearMap.toSpanSingleton_apply, one_smul,
      show (b ⊗ₜ[Γ(V, U.1)] sU L s₀ U.1 : Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1) ⊗[Γ(V, U.1)] Γ(L, U.1)) =
          b • ((1 : Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1)) ⊗ₜ[Γ(V, U.1)] sU L s₀ U.1) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul, hβ]
  have hfun : (fun b : Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1) => b • eta Z₀ L U.1 (sU L s₀ U.1)) = Λ := funext fun b => (hΛ b).symm
  rw [hfun]
  exact Λ.bijective

theorem exists_affine_disjoint (C : Closeds V) (z : redSub Z₀) (hz : (redι Z₀).base z ∉ C) :
    ∃ U : V.affineOpens, (redι Z₀).base z ∈ U.1 ∧ Disjoint (U.1 : Set V) C := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, hUc⟩ :=
    V.isBasis_affineOpens.exists_subset_of_mem_open (show (redι Z₀).base z ∈ ((C : Set V)ᶜ) from hz)
      C.isClosed.isOpen_compl
  exact ⟨⟨U, hU⟩, hzU, Set.subset_compl_iff_disjoint_right.mp hUc⟩

end Section

section Main

variable {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) [IsProper π]
  (K : V.OrderedAffineCover) (L : V.Modules)
  (hL : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
    Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
  (s : 𝟙_ V.Modules ⟶ L)
  (Z₀ : Closeds V) (hZ₀ : (Z₀ : Set V).Nonempty)
  (hint : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme)
  (hs : ¬ (Z₀ : Set V) ⊆ (Scheme.Modules.zeroSchemeIdeal s).support)

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq.EulerCharacteristicTwistStep (subschemeSectionsAlgebra)
attribute [local instance] subschemeSectionsAlgebra

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq.EulerCharacteristicTwistStep (IdealSubschemeStructureModule M ThetaHom ThetaHom_bijective W YI eta exists_affine_nonempty idealKernelModule_isCoherent_and_isQuasicoherent idealSubschemeStructureModule_supportedIn_properties idealSupport_lt_of_isIntegral map_eta ne_bot_of_ideal_ne_bot sesI subschemeStructureModule_supportedIn_properties)
open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq_monoidalV2.EulerCharacteristicTwistStep (eulerChar_eq_of_bijective eulerChar_twist_add)
open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_isReduced_range_eq_of_isClosed_of_mul_mem.GoodReductionJacobian.RelativeGroupLaw.ClosedSubmonoidC2 (range_redι redSub redι)
include hL hZ₀ hint hs in
theorem main :
    ∃ (Y₁ : Closeds V) (G₁ : OModulePresheaf π),
      Y₁ < Z₀ ∧ (Y₁ : Set V) ⊆ (Scheme.Modules.zeroSchemeIdeal s).support ∧
      G₁.IsCoherent ∧ G₁.IsQuasicoherent ∧ G₁.SupportedIn Y₁ ∧
      ∀ n : ℕ,
        ((FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq.EulerCharacteristicTwistStep.OZ π Z₀).twist (L.tensorPow (n + 1))).eulerChar K - ((FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq.EulerCharacteristicTwistStep.OZ π Z₀).twist (L.tensorPow n)).eulerChar K =
        (G₁.twist (L.tensorPow (n + 1))).eulerChar K := by
  have : IsIntegral (redSub Z₀) := hint
  have hLi : Scheme.Modules.IsInvertible L := ⟨hL⟩
  have hM : Scheme.Modules.IsInvertible (M Z₀ L) := hLi.pullback (redι Z₀)

  set C : Closeds V := (Scheme.Modules.zeroSchemeIdeal s).support with hC
  set s₀ : Γ(L, ⊤) := s.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1) with hs₀
  have hframe : ∀ U : V.Opens, Disjoint (U : Set V) C → Scheme.Modules.IsFrameOn s₀ U := fun U hU =>
    hLi.isFrameOn_app_of_disjoint_support_zeroSchemeIdeal s U hU
  set σ : Γ(M Z₀ L, redι Z₀ ⁻¹ᵁ ⊤) := eta Z₀ L ⊤ s₀ with hσdef
  have eta_sU : ∀ U : V.Opens,
      eta Z₀ L U (sU L s₀ U) = (M Z₀ L).presheaf.map (homOfLE ((Opens.map (redι Z₀).base).monotone le_top)).op σ :=
    fun U => (map_eta Z₀ L (le_top : U ≤ ⊤) s₀).symm

  have hβ' : ∀ U : V.affineOpens,
      ∃ βU : Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1) ⊗[Γ(V, U.1)] Γ(L, U.1) ≃ₗ[Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1)] Γ(M Z₀ L, redι Z₀ ⁻¹ᵁ U.1),
        ∀ y : Γ(L, U.1), βU (1 ⊗ₜ y) = eta Z₀ L U.1 y := fun U =>
    Scheme.Modules.IsInvertible.exists_baseChange_sections_linearEquiv_pullback (redι Z₀) hLi U.1 U.2 (W Z₀ U).2
  choose β hβ using hβ'

  have keyA : ∀ z : redSub Z₀, (redι Z₀).base z ∉ C → ∃ U : V.affineOpens, (redι Z₀).base z ∈ U.1 ∧
      Function.Bijective fun b : Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1) =>
        b • (M Z₀ L).presheaf.map (homOfLE ((Opens.map (redι Z₀).base).monotone (le_top : U.1 ≤ ⊤))).op σ := by
    intro z hz
    obtain ⟨U, hzU, hUC⟩ := exists_affine_disjoint Z₀ C z hz
    refine ⟨U, hzU, ?_⟩
    rw [← eta_sU]
    exact bijective_smul_eta Z₀ L s₀ U (hframe U.1 hUC) (β U) (hβ U)

  obtain ⟨v, hvZ, hvC⟩ := Set.not_subset.mp hs
  have hvr : v ∈ Set.range (redι Z₀).base := by rw [range_redι]; exact hvZ
  obtain ⟨z₁, rfl⟩ := hvr
  have hσ : σ ≠ 0 := by
    intro hσ0
    obtain ⟨U, hzU, hbij⟩ := keyA z₁ hvC
    have : Nonempty ((redι Z₀ ⁻¹ᵁ U.1 : (redSub Z₀).Opens) : Scheme.{u}) := ⟨⟨z₁, hzU⟩⟩
    have h01 := hbij.1 (show (fun b : Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1) =>
        b • (M Z₀ L).presheaf.map (homOfLE ((Opens.map (redι Z₀).base).monotone (le_top : U.1 ≤ ⊤))).op σ) 0 =
      (fun b : Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1) =>
        b • (M Z₀ L).presheaf.map (homOfLE ((Opens.map (redι Z₀).base).monotone (le_top : U.1 ≤ ⊤))).op σ) 1 by
      simp only [hσ0, map_zero, smul_zero])
    exact zero_ne_one h01

  obtain ⟨φ₀, hφ₀res, hφ₀lin, hφ₀inj⟩ :=
    Scheme.Modules.IsInvertible.exists_functionField_presentation (M Z₀ L) hM
  have hneT : Nonempty ((redι Z₀ ⁻¹ᵁ (⊤ : V.Opens) : (redSub Z₀).Opens) : Scheme.{u}) := ⟨⟨z₁, trivial⟩⟩
  set c : (redSub Z₀).functionField := φ₀ (redι Z₀ ⁻¹ᵁ ⊤) σ with hcdef
  have hc : c ≠ 0 := fun h => hσ ((injective_iff_map_eq_zero (φ₀ (redι Z₀ ⁻¹ᵁ ⊤))).mp (hφ₀inj _ hneT) σ h)
  let φ : ∀ O : (redSub Z₀).Opens, Γ(M Z₀ L, O) →+ ((redSub Z₀).functionField : Type u) := fun O =>
    (AddMonoidHom.mulLeft c⁻¹).comp (φ₀ O)
  have φ_apply : ∀ (O : (redSub Z₀).Opens) (m : Γ(M Z₀ L, O)), φ O m = c⁻¹ * φ₀ O m := fun O m => rfl
  have hφres : ∀ (O O' : (redSub Z₀).Opens) (h : O' ≤ O), Nonempty O' →
      ∀ m : Γ(M Z₀ L, O), φ O' ((M Z₀ L).presheaf.map (homOfLE h).op m) = φ O m := fun O O' h hO' m => by
    rw [φ_apply, φ_apply, hφ₀res O O' h hO' m]
  have hφlin : ∀ (O : (redSub Z₀).Opens) [Nonempty O] (a : Γ(redSub Z₀, O)) (m : Γ(M Z₀ L, O)),
      φ O (a • m) = algebraMap Γ(redSub Z₀, O) (redSub Z₀).functionField a * φ O m := fun O _ a m => by
    rw [φ_apply, φ_apply, hφ₀lin O a m]; ring
  have hφinj : ∀ O : (redSub Z₀).Opens, Nonempty O → Function.Injective (φ O) := fun O hO x y hxy => by
    rw [φ_apply, φ_apply] at hxy
    exact hφ₀inj O hO (mul_left_cancel₀ (inv_ne_zero hc) hxy)
  have hφσ : φ (redι Z₀ ⁻¹ᵁ ⊤) σ = 1 := by rw [φ_apply, ← hcdef, inv_mul_cancel₀ hc]
  have hφσ' : ∀ (O : (redSub Z₀).Opens) (h : O ≤ redι Z₀ ⁻¹ᵁ ⊤), Nonempty O →
      φ O ((M Z₀ L).presheaf.map (homOfLE h).op σ) = 1 := fun O h hO => by rw [hφres _ O h hO σ, hφσ]

  obtain ⟨I, J, e, hIchar, hIJ, hemul, henat⟩ :=
    Scheme.Modules.IsInvertible.exists_idealSheafData_tensor_linearEquiv_of_presentation (M Z₀ L) hM φ
      ⟨hφres, fun O _ a m => hφlin O a m, hφinj⟩
  have hinjO : ∀ (O : (redSub Z₀).Opens) [Nonempty O],
      Function.Injective (algebraMap Γ(redSub Z₀, O) (redSub Z₀).functionField) := fun O _ =>
    (redSub Z₀).germToFunctionField_injective O

  have keyC : ∀ z : redSub Z₀, z ∉ J.support := by
    intro z
    obtain ⟨Ut, t, hzUt, ht⟩ := hM.exists_isFrameOn z
    obtain ⟨_, ⟨O, hO, rfl⟩, hzO, hOU⟩ := (redSub Z₀).isBasis_affineOpens.exists_subset_of_mem_open hzUt Ut.isOpen
    have hOne : Nonempty (O : Scheme.{u}) := ⟨⟨z, hzO⟩⟩
    set tO : Γ(M Z₀ L, O) := (M Z₀ L).presheaf.map (homOfLE hOU).op t with htO
    have hbij : Function.Bijective fun g : Γ(redSub Z₀, O) => g • tO := ht.bijective hOU hOU
    have hOT : O ≤ redι Z₀ ⁻¹ᵁ ⊤ := fun _ _ => trivial
    obtain ⟨f, hf⟩ := hbij.2 ((M Z₀ L).presheaf.map (homOfLE hOT).op σ)
    have hft : algebraMap Γ(redSub Z₀, O) (redSub Z₀).functionField f * φ O tO = 1 := by
      rw [← hφlin O f tO, show f • tO = (M Z₀ L).presheaf.map (homOfLE hOT).op σ from hf, hφσ' O hOT hOne]
    have hfI : f ∈ I.ideal ⟨O, hO⟩ := by
      rw [hIchar ⟨O, hO⟩ f]
      intro m
      obtain ⟨g, rfl⟩ := hbij.2 m
      refine ⟨g, ?_⟩
      show _ = _ * φ O (g • tO)
      rw [hφlin O g tO, ← mul_assoc, mul_comm (algebraMap _ _ f), mul_assoc, hft, mul_one]
    have h1 : ((e ⟨O, hO⟩ (⟨f, hfI⟩ ⊗ₜ tO) : ↥(J.ideal ⟨O, hO⟩)) : Γ(redSub Z₀, O)) = 1 := by
      apply hinjO O
      rw [hemul ⟨O, hO⟩ ⟨f, hfI⟩ tO, map_one]
      exact hft
    have hJtop : J.ideal ⟨O, hO⟩ = ⊤ := by
      rw [Ideal.eq_top_iff_one, ← h1]
      exact (e ⟨O, hO⟩ (⟨f, hfI⟩ ⊗ₜ tO)).2
    exact notMem_support_of_ideal_eq_top J ⟨O, hO⟩ hzO hJtop

  have keyD : ∀ z : redSub Z₀, (redι Z₀).base z ∉ C → z ∉ I.support := by
    intro z hz
    obtain ⟨U, hzU, hbij⟩ := keyA z hz
    have hWne : Nonempty ((redι Z₀ ⁻¹ᵁ U.1 : (redSub Z₀).Opens) : Scheme.{u}) := ⟨⟨z, hzU⟩⟩
    have hWT : redι Z₀ ⁻¹ᵁ U.1 ≤ redι Z₀ ⁻¹ᵁ ⊤ := (Opens.map (redι Z₀).base).monotone le_top
    have h1I : (1 : Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1)) ∈ I.ideal (W Z₀ U) := by
      rw [hIchar (W Z₀ U) 1]
      intro m
      obtain ⟨b, rfl⟩ := hbij.2 m
      refine ⟨b, ?_⟩
      show _ = _ * φ (redι Z₀ ⁻¹ᵁ U.1) (b • (M Z₀ L).presheaf.map (homOfLE hWT).op σ)
      rw [hφlin _ b, hφσ' _ hWT hWne, mul_one, map_one, one_mul]
    exact notMem_support_of_ideal_eq_top I (W Z₀ U) hzU ((Ideal.eq_top_iff_one _).mpr h1I)

  obtain ⟨O, hO⟩ := exists_affine_nonempty Z₀ hZ₀
  have hI : I ≠ ⊥ := ne_bot_of_ideal_ne_bot Z₀ I O (hIJ O hO).1
  have hYsub : ((YI Z₀ I : Closeds V) : Set V) ⊆ C := by
    rintro y ⟨w, rfl⟩
    by_contra hy
    have hw : I.subschemeι.base w ∈ (I.support : Set (redSub Z₀)) := by
      rw [← I.range_subschemeι]; exact ⟨w, rfl⟩
    exact keyD (I.subschemeι.base w) hy hw
  have hYJ : YI Z₀ J = ⊥ := by
    refine SetLike.ext' (Set.eq_empty_iff_forall_notMem.mpr ?_)
    rintro y ⟨w, rfl⟩
    have hw : J.subschemeι.base w ∈ (J.support : Set (redSub Z₀)) := by
      rw [← J.range_subschemeι]; exact ⟨w, rfl⟩
    exact keyC _ hw
  have hGJ : ∀ n : ℕ, ((IdealSubschemeStructureModule π Z₀ J).twist (L.tensorPow n)).eulerChar K = 0 := fun n => by
    refine eulerChar_eq_zero_of_supportedIn_bot π K _ ?_
    have hsupp : (IdealSubschemeStructureModule π Z₀ J).SupportedIn (YI Z₀ J) := (idealSubschemeStructureModule_supportedIn_properties π Z₀ J).2.2
    rw [hYJ] at hsupp
    exact ((IdealSubschemeStructureModule π Z₀ J).isQuasicoherent_isCoherent_supportedIn_tensor (ofModules π (L.tensorPow n))).2.2 ⊥
      (Or.inl hsupp)
  refine ⟨YI Z₀ I, IdealSubschemeStructureModule π Z₀ I, idealSupport_lt_of_isIntegral Z₀ I hint hI, hYsub,
    (idealSubschemeStructureModule_supportedIn_properties π Z₀ I).1, (idealSubschemeStructureModule_supportedIn_properties π Z₀ I).2.1, (idealSubschemeStructureModule_supportedIn_properties π Z₀ I).2.2, fun n => ?_⟩

  have h1 := eulerChar_twist_add π K L hL (sesI π Z₀ I) (idealKernelModule_isCoherent_and_isQuasicoherent π Z₀ I).1 (idealKernelModule_isCoherent_and_isQuasicoherent π Z₀ I).2
    (subschemeStructureModule_supportedIn_properties π Z₀).1 (subschemeStructureModule_supportedIn_properties π Z₀).2.1 (idealSubschemeStructureModule_supportedIn_properties π Z₀ I).1 (idealSubschemeStructureModule_supportedIn_properties π Z₀ I).2.1 (n + 1)
  have h2 := eulerChar_twist_add π K L hL (sesI π Z₀ J) (idealKernelModule_isCoherent_and_isQuasicoherent π Z₀ J).1 (idealKernelModule_isCoherent_and_isQuasicoherent π Z₀ J).2
    (subschemeStructureModule_supportedIn_properties π Z₀).1 (subschemeStructureModule_supportedIn_properties π Z₀).2.1 (idealSubschemeStructureModule_supportedIn_properties π Z₀ J).1 (idealSubschemeStructureModule_supportedIn_properties π Z₀ J).2.1 n
  have h3 := eulerChar_eq_of_bijective π K (ThetaHom π Z₀ L hLi I J e β n henat hβ)
    (ThetaHom_bijective π Z₀ L hLi I J e β n henat hβ)
  have h4 := hGJ n
  omega

end Main

end SectionTwistStep

theorem _root_.AlgebraicGeometry.OModulePresheaf.exists_eulerChar_twist_pushforwardUnit_succ_sub_eq_of_not_subset_support_zeroSchemeIdeal
    {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) [IsProper π]
    (K : V.OrderedAffineCover) (L : V.Modules)
    (hL : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (s : 𝟙_ V.Modules ⟶ L)
    (Z₀ : Closeds V) (hZ₀ : (Z₀ : Set V).Nonempty)
    (hint : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme)
    (hs : ¬ (Z₀ : Set V) ⊆ (Scheme.Modules.zeroSchemeIdeal s).support) :
    ∃ (Y₁ : Closeds V) (G₁ : OModulePresheaf π),
      Y₁ < Z₀ ∧ (Y₁ : Set V) ⊆ (Scheme.Modules.zeroSchemeIdeal s).support ∧
      G₁.IsCoherent ∧ G₁.IsQuasicoherent ∧ G₁.SupportedIn Y₁ ∧
      ∀ n : ℕ,
        ((OModulePresheaf.pushforwardUnit π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι).twist
              (L.tensorPow (n + 1))).eulerChar K -
          ((OModulePresheaf.pushforwardUnit π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι).twist
              (L.tensorPow n)).eulerChar K =
        (G₁.twist (L.tensorPow (n + 1))).eulerChar K :=
  SectionTwistStep.main π K L hL s Z₀ hZ₀ hint hs
end S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq_of_not_subset_support_zeroSchemeIdeal
end FermatProofs
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_degree_lt_of_forall_eulerChar_twist_tensorPow_eq_of_inter_iInter_support_zeroSchemeIdeal_eq_empty
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU
attribute [-instance] AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Polynomial AlgebraicGeometry.Polynomial TopologicalSpace"
open scoped TensorProduct

namespace SectionVanishing

section ZeroLoci

variable {V : Scheme.{u}} {L : V.Modules} {r : ℕ} (s : Fin r → (𝟙_ V.Modules ⟶ L))

def zl (J : Finset (Fin r)) : Set V := ⋂ i ∈ J, ((Scheme.Modules.zeroSchemeIdeal (s i)).support : Set V)

theorem commonZeroLocus_eq_inter_erase {J : Finset (Fin r)} {i : Fin r} (hi : i ∈ J) :
    zl s J = ((Scheme.Modules.zeroSchemeIdeal (s i)).support : Set V) ∩ zl s (J.erase i) := by
  classical
  conv_lhs => rw [← Finset.insert_erase hi]
  rw [zl, zl, Finset.set_biInter_insert]

theorem commonZeroLocus_empty : zl s ∅ = Set.univ := by
  simp [zl]

theorem commonZeroLocus_univ : zl s Finset.univ = ⋂ i, ((Scheme.Modules.zeroSchemeIdeal (s i)).support : Set V) := by
  simp [zl]

end ZeroLoci

section Inputs

variable {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k))
variable (K : V.OrderedAffineCover) (L : V.Modules)
  (hL : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
    Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
  {r : ℕ} (s : Fin r → (𝟙_ V.Modules ⟶ L))

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_polynomial_forall_eulerChar_twist_tensorPow_eq_monoidalV2.EulerCharacteristicDatum (chi)
def P (J : Finset (Fin r)) (G : OModulePresheaf π) : Prop :=
  ∃ p : ℚ[X], p.degree < (J.card : ℕ) ∧ ∀ n : ℕ, (chi π K L G n : ℚ) = p.eval (n : ℚ)

def Q (Y : Closeds V) (G : OModulePresheaf π) : Prop :=
  ∀ J : Finset (Fin r), (Y : Set V) ∩ zl s J = ∅ → P π K L J G

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_polynomial_forall_eulerChar_twist_tensorPow_eq_monoidalV2.EulerCharacteristicDatum (chi_eq_zero_of_subsingleton)
theorem Q_zero [IsSeparated π] (Y : Closeds V) (G : OModulePresheaf π)
    (hG : ∀ U : V.affineOpens, Subsingleton (G.obj U.1)) : Q π K L s Y G := fun J _ =>
  ⟨0, by rw [degree_zero]; exact WithBot.bot_lt_coe _, fun n => by
    rw [chi_eq_zero_of_subsingleton π K L G hG n, eval_zero]; simp⟩

theorem Q_mono (Y Y' : Closeds V) (G : OModulePresheaf π) (h : Y' ≤ Y) (hQ : Q π K L s Y' G) : Q π K L s Y G :=
  fun J hJ => hQ J (Set.eq_empty_of_subset_empty (fun _ hx => hJ ▸ ⟨h hx.1, hx.2⟩))

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_polynomial_forall_eulerChar_twist_tensorPow_eq_monoidalV2.EulerCharacteristicDatum (chi_add)
include hL in
theorem Q_ext [IsProper π] (Y : Closeds V) (G₁ G₂ G₃ : OModulePresheaf π)
    (hS : Nonempty (OModulePresheaf.AffSES G₁ G₂ G₃))
    (h₁c : G₁.IsCoherent) (h₁q : G₁.IsQuasicoherent) (h₂c : G₂.IsCoherent) (h₂q : G₂.IsQuasicoherent)
    (h₃c : G₃.IsCoherent) (h₃q : G₃.IsQuasicoherent) :
    (Q π K L s Y G₁ → Q π K L s Y G₃ → Q π K L s Y G₂) ∧ (Q π K L s Y G₁ → Q π K L s Y G₂ → Q π K L s Y G₃) ∧
      (Q π K L s Y G₂ → Q π K L s Y G₃ → Q π K L s Y G₁) := by
  obtain ⟨S⟩ := hS
  have hadd := chi_add π K L hL S h₁c h₁q h₂c h₂q h₃c h₃q
  refine ⟨fun hQ₁ hQ₃ J hJ => ?_, fun hQ₁ hQ₂ J hJ => ?_, fun hQ₂ hQ₃ J hJ => ?_⟩
  · obtain ⟨p₁, hp₁, h₁⟩ := hQ₁ J hJ
    obtain ⟨p₃, hp₃, h₃⟩ := hQ₃ J hJ
    refine ⟨p₁ + p₃, (degree_add_le _ _).trans_lt (max_lt hp₁ hp₃), fun n => ?_⟩
    rw [hadd n, eval_add, ← h₁ n, ← h₃ n]; push_cast; ring
  · obtain ⟨p₁, hp₁, h₁⟩ := hQ₁ J hJ
    obtain ⟨p₂, hp₂, h₂⟩ := hQ₂ J hJ
    refine ⟨p₂ - p₁, (degree_sub_le _ _).trans_lt (max_lt hp₂ hp₁), fun n => ?_⟩
    rw [eval_sub, ← h₁ n, ← h₂ n, hadd n]; push_cast; ring
  · obtain ⟨p₂, hp₂, h₂⟩ := hQ₂ J hJ
    obtain ⟨p₃, hp₃, h₃⟩ := hQ₃ J hJ
    refine ⟨p₂ - p₃, (degree_sub_le _ _).trans_lt (max_lt hp₂ hp₃), fun n => ?_⟩
    rw [eval_sub, ← h₂ n, ← h₃ n, hadd n]; push_cast; ring

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_polynomial_forall_eulerChar_twist_tensorPow_eq_monoidalV2.EulerCharacteristicDatum (poly_of_delta)
include hL in

theorem hInt [IsProper π] (Z₀ : Closeds V) (hne : (Z₀ : Set V).Nonempty)
    (hint : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme)
    (ih : ∀ Y' < Z₀, ∀ G : OModulePresheaf π, G.IsCoherent → G.IsQuasicoherent → G.SupportedIn Y' →
      Q π K L s Y' G) :
    Q π K L s Z₀ (FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_polynomial_forall_eulerChar_twist_tensorPow_eq_monoidalV2.EulerCharacteristicDatum.OZ π Z₀) := by
  suffices H : ∀ (m : ℕ) (J : Finset (Fin r)), J.card ≤ m → (Z₀ : Set V) ∩ zl s J = ∅ → P π K L J (FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_polynomial_forall_eulerChar_twist_tensorPow_eq_monoidalV2.EulerCharacteristicDatum.OZ π Z₀) from
    fun J hJ => H J.card J le_rfl hJ
  intro m
  induction m with
  | zero =>
    intro J hJm hJ
    have hJ0 : J = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hJm)
    rw [hJ0, commonZeroLocus_empty, Set.inter_univ] at hJ
    exact absurd hJ hne.ne_empty
  | succ m ihm =>
    intro J hJm hJ
    by_cases hvan : ∃ i ∈ J, (Z₀ : Set V) ⊆ ((Scheme.Modules.zeroSchemeIdeal (s i)).support : Set V)
    ·
      obtain ⟨i, hi, hsub⟩ := hvan
      have hJ' : (Z₀ : Set V) ∩ zl s (J.erase i) = ∅ := by
        rw [commonZeroLocus_eq_inter_erase s hi] at hJ
        rw [← hJ]
        ext x
        exact ⟨fun hx => ⟨hx.1, hsub hx.1, hx.2⟩, fun hx => ⟨hx.1, hx.2.2⟩⟩
      have hcard : (J.erase i).card ≤ m := by
        rw [Finset.card_erase_of_mem hi]; omega
      obtain ⟨p, hp, hχ⟩ := ihm (J.erase i) hcard hJ'
      refine ⟨p, hp.trans_le ?_, hχ⟩
      exact_mod_cast Finset.card_erase_le
    · push Not at hvan
      have hJne : J.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        rintro rfl
        rw [commonZeroLocus_empty, Set.inter_univ] at hJ
        exact hne.ne_empty hJ
      obtain ⟨i, hi⟩ := hJne

      obtain ⟨Y₁, G₁, hY₁, hY₁s, h₁c, h₁q, h₁s, hΔ⟩ :=
        OModulePresheaf.exists_eulerChar_twist_pushforwardUnit_succ_sub_eq_of_not_subset_support_zeroSchemeIdeal
          π K L hL (s i) Z₀ hne hint (hvan i hi)
      have hJ' : (Y₁ : Set V) ∩ zl s (J.erase i) = ∅ := by
        rw [commonZeroLocus_eq_inter_erase s hi] at hJ
        refine Set.eq_empty_of_subset_empty fun x hx => ?_
        rw [← hJ]
        exact ⟨hY₁.le hx.1, hY₁s hx.1, hx.2⟩
      obtain ⟨p₁, hp₁, hχ₁⟩ := ih Y₁ hY₁ G₁ h₁c h₁q h₁s (J.erase i) hJ'
      have hcardJ : J.card = (J.erase i).card + 1 := by
        rw [Finset.card_erase_of_mem hi]
        have := Finset.card_pos.mpr ⟨i, hi⟩
        omega

      have hq : (p₁.comp (X + 1)).degree < ((J.erase i).card : ℕ) := by
        by_cases h1 : p₁ = 0
        · simp [h1]
        · have hn : p₁.natDegree < (J.erase i).card := (natDegree_lt_iff_degree_lt h1).mpr hp₁
          refine (degree_le_natDegree).trans_lt ?_
          have hc : (p₁.comp (X + 1)).natDegree ≤ p₁.natDegree := by
            refine natDegree_comp_le.trans ?_
            have : (X + 1 : ℚ[X]).natDegree = 1 := by simp
            rw [this, mul_one]
          exact_mod_cast lt_of_le_of_lt hc hn
      obtain ⟨p, hp, hχ⟩ := poly_of_delta (fun n => (chi π K L (FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_polynomial_forall_eulerChar_twist_tensorPow_eq_monoidalV2.EulerCharacteristicDatum.OZ π Z₀) n : ℚ)) _ _ hq fun n => by
        have := hΔ n
        rw [eval_comp, eval_add, eval_X, eval_one]
        have h1 := hχ₁ (n + 1)
        push_cast at h1
        rw [← h1]
        show (chi π K L (FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_polynomial_forall_eulerChar_twist_tensorPow_eq_monoidalV2.EulerCharacteristicDatum.OZ π Z₀) (n + 1) : ℚ) - chi π K L (FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_polynomial_forall_eulerChar_twist_tensorPow_eq_monoidalV2.EulerCharacteristicDatum.OZ π Z₀) n = _
        exact_mod_cast this
      exact ⟨p, by rw [hcardJ]; exact hp, hχ⟩

include hL in

theorem Q_all [IsProper π] :
    ∀ (Y : Closeds V) (G : OModulePresheaf π), G.IsCoherent → G.IsQuasicoherent → G.SupportedIn Y →
      Q π K L s Y G :=
  OModulePresheaf.forall_coherent_of_forall_integral π (Q π K L s)
    (fun Y G hG => Q_zero π K L s Y G hG) (fun Y Y' G h hQ => Q_mono π K L s Y Y' G h hQ)
    (fun Y G₁ G₂ G₃ hS h₁c h₁q h₂c h₂q h₃c h₃q => Q_ext π K L hL s Y G₁ G₂ G₃ hS h₁c h₁q h₂c h₂q h₃c h₃q)
    (fun Z₀ hne hint ih => hInt π K L hL s Z₀ hne hint ih)

include hL in
private theorem _root_.SectionVanishing.card [IsProper π] (G : OModulePresheaf π) (hc : G.IsCoherent) (hq : G.IsQuasicoherent)
    (Y : Closeds V) (hY : G.SupportedIn Y)
    (hs : (Y : Set V) ∩ ⋂ i, ((Scheme.Modules.zeroSchemeIdeal (s i)).support : Set V) = ∅)
    (p : Polynomial ℚ) (hp : ∀ n : ℕ, ((G.twist (L.tensorPow n)).eulerChar K : ℚ) = p.eval (n : ℚ)) :
    p.degree < r := by
  have hJ : (Y : Set V) ∩ zl s Finset.univ = ∅ := by rw [commonZeroLocus_univ]; exact hs
  obtain ⟨p', hp', hχ⟩ := Q_all π K L hL s Y G hc hq hY Finset.univ hJ
  have hpp' : p = p' := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono (s := Set.range (fun n : ℕ => (n : ℚ))) ?_
      (Set.infinite_range_of_injective Nat.cast_injective)
    rintro _ ⟨n, rfl⟩
    exact (hp n).symm.trans (hχ n)
  rw [hpp']
  simpa [Finset.card_univ, Fintype.card_fin] using hp'

p2m_export "SectionVanishing" "card"
end Inputs

end SectionVanishing

theorem _root_.AlgebraicGeometry.OModulePresheaf.degree_lt_of_forall_eulerChar_twist_tensorPow_eq_of_inter_iInter_support_zeroSchemeIdeal_eq_empty
    {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) [IsProper π]
    (K : V.OrderedAffineCover) (L : V.Modules)
    (hL : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    {r : ℕ} (s : Fin r → (𝟙_ V.Modules ⟶ L))
    (G : OModulePresheaf π) (hc : G.IsCoherent) (hq : G.IsQuasicoherent)
    (Y : Closeds V) (hY : G.SupportedIn Y)
    (hs : (Y : Set V) ∩ ⋂ i, ((Scheme.Modules.zeroSchemeIdeal (s i)).support : Set V) = ∅)
    (p : Polynomial ℚ)
    (hp : ∀ n : ℕ, ((G.twist (L.tensorPow n)).eulerChar K : ℚ) = p.eval (n : ℚ)) :
    p.degree < r :=
  SectionVanishing.card π K L hL s G hc hq Y hY hs p hp
end S_AlgebraicGeometry_OModulePresheaf_degree_lt_of_forall_eulerChar_twist_tensorPow_eq_of_inter_iInter_support_zeroSchemeIdeal_eq_empty
end FermatProofs
end

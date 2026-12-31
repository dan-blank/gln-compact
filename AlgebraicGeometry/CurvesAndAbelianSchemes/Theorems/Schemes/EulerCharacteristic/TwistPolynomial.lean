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
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Polynomials.ForwardDifferencePolynomialCriterion
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Topology.KrullDimension.ProperClosedSubset
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.DevissageInduction
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianReducedClosedSubgroup
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.TensorPowerPolynomialMonoidal
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU
attribute [-instance] AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry TopologicalSpace Opposite"
open scoped TensorProduct

namespace EulerCharacteristicTwistStep

open AlgebraicGeometry.OModulePresheaf

section Setup

variable {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) (Z₀ : Closeds V)


open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_isReduced_range_eq_of_isClosed_of_mul_mem.GoodReductionJacobian.RelativeGroupLaw.ClosedSubmonoidC2 (redι)
noncomputable abbrev OZ : OModulePresheaf π := pushforwardUnit π (redι Z₀)

open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_isReduced_range_eq_of_isClosed_of_mul_mem.GoodReductionJacobian.RelativeGroupLaw.ClosedSubmonoidC2 (redSub)
variable (I : (redSub Z₀).IdealSheafData)

noncomputable abbrev ιI : I.subscheme ⟶ V := I.subschemeι ≫ redι Z₀

noncomputable abbrev IdealSubschemeStructureModule : OModulePresheaf π := pushforwardUnit π (ιI Z₀ I)

noncomputable abbrev W (U : V.affineOpens) : (redSub Z₀).affineOpens := ⟨redι Z₀ ⁻¹ᵁ U.1, U.2.preimage _⟩

theorem W_le {U U' : V.affineOpens} (h : U.1 ≤ U'.1) : (W Z₀ U).1 ≤ (W Z₀ U').1 :=
  (Opens.map (redι Z₀).base).monotone h

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq_monoidalV2.EulerCharacteristicTwistStep (appLE_rfl_apply)
theorem appLE_comp_apply (U : V.Opens) (a : Γ(V, U)) :
    (show Γ(I.subscheme, I.subschemeι ⁻¹ᵁ (redι Z₀ ⁻¹ᵁ U)) from (ιI Z₀ I).appLE U ((ιI Z₀ I) ⁻¹ᵁ U) le_rfl a) =
      I.subschemeι.app (redι Z₀ ⁻¹ᵁ U) ((redι Z₀).appLE U (redι Z₀ ⁻¹ᵁ U) le_rfl a) := by
  rw [appLE_rfl_apply, appLE_rfl_apply]
  rfl

noncomputable def rho : Hom (OZ π Z₀) (IdealSubschemeStructureModule π Z₀ I) where
  app U :=
    { toFun := fun x => show Γ(I.subscheme, (ιI Z₀ I) ⁻¹ᵁ U) from I.subschemeι.app (redι Z₀ ⁻¹ᵁ U) x
      map_add' := fun x y => map_add _ x y
      map_smul' := fun r x => by
        letI := Scheme.TwoAffineOpenCover.algebraOfHom π U
        show I.subschemeι.app _ ((Scheme.TwoAffineOpenCover.algebraOfHom (redι Z₀ ≫ π) (redι Z₀ ⁻¹ᵁ U)).algebraMap r *
            (show Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U) from x)) =
          (show Γ(I.subscheme, I.subschemeι ⁻¹ᵁ (redι Z₀ ⁻¹ᵁ U)) from
            (Scheme.TwoAffineOpenCover.algebraOfHom (ιI Z₀ I ≫ π) ((ιI Z₀ I) ⁻¹ᵁ U)).algebraMap r) *
            I.subschemeι.app (redι Z₀ ⁻¹ᵁ U) x
        rw [map_mul]
        congr 1
        rw [← appLE_algebraMap (π := π) (redι Z₀) U r, ← appLE_comp_apply]
        exact appLE_algebraMap (π := π) (ιI Z₀ I) U r }
  app_smul U a x := by
    show I.subschemeι.app _ ((redι Z₀).appLE U (redι Z₀ ⁻¹ᵁ U) le_rfl a * (show Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U) from x)) =
      (show Γ(I.subscheme, I.subschemeι ⁻¹ᵁ (redι Z₀ ⁻¹ᵁ U)) from (ιI Z₀ I).appLE U ((ιI Z₀ I) ⁻¹ᵁ U) le_rfl a) *
        I.subschemeι.app (redι Z₀ ⁻¹ᵁ U) x
    rw [map_mul, appLE_comp_apply]
  naturality {U U'} h := by
    refine LinearMap.ext fun x => ?_
    have := CategoryTheory.ConcreteCategory.congr_hom
      (I.subschemeι.naturality (homOfLE ((Opens.map (redι Z₀).base).monotone h)).op) (show Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U') from x)
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at this
    exact this

theorem rho_app (U : V.Opens) (x : Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U)) :
    (rho π Z₀ I).app U (show (OZ π Z₀).obj U from x) =
      (show (IdealSubschemeStructureModule π Z₀ I).obj U from I.subschemeι.app (redι Z₀ ⁻¹ᵁ U) x) := rfl

noncomputable abbrev KI : OModulePresheaf π := ker (rho π Z₀ I)

noncomputable def sesI : AffSES (KI π Z₀ I) (OZ π Z₀) (IdealSubschemeStructureModule π Z₀ I) where
  inc := (kerImSES (rho π Z₀ I)).inc.toAffHom
  proj := (rho π Z₀ I).toAffHom
  injective _ := Subtype.val_injective
  surjective U := I.subschemeι_app_surjective (W Z₀ U)
  exact U := Submodule.range_subtype _

theorem mem_idealKernelModule_iff (U : V.affineOpens) (x : Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1)) :
    (show (OZ π Z₀).obj U.1 from x) ∈ LinearMap.ker ((rho π Z₀ I).app U.1) ↔ x ∈ I.ideal (W Z₀ U) := by
  rw [LinearMap.mem_ker, ← I.ker_subschemeι_app (W Z₀ U)]
  exact Iff.rfl

@[reducible] noncomputable def subschemeSectionsAlgebra (U : V.affineOpens) : Algebra Γ(V, U.1) Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1) :=
  ((redι Z₀).app U.1).hom.toAlgebra

noncomputable def kappa (U : V.affineOpens) :
    letI := subschemeSectionsAlgebra Z₀ U
    (KI π Z₀ I).obj U.1 ≃ₗ[Γ(V, U.1)] ↥(I.ideal (W Z₀ U)) :=
  letI := subschemeSectionsAlgebra Z₀ U
  { toFun := fun x => ⟨(show (OZ π Z₀).obj U.1 from x.1), (mem_idealKernelModule_iff π Z₀ I U x.1).mp x.2⟩
    invFun := fun y => ⟨(show (OZ π Z₀).obj U.1 from y.1), (mem_idealKernelModule_iff π Z₀ I U y.1).mpr y.2⟩
    left_inv := fun x => rfl
    right_inv := fun y => rfl
    map_add' := fun x y => rfl
    map_smul' := fun a x => by
      refine Subtype.ext ?_
      show (redι Z₀).appLE U.1 (redι Z₀ ⁻¹ᵁ U.1) le_rfl a * (show Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1) from x.1) =
        (redι Z₀).app U.1 a * (show Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1) from x.1)
      rw [appLE_rfl_apply] }

theorem kappa_coe (U : V.affineOpens) (x : (KI π Z₀ I).obj U.1) :
    ((kappa π Z₀ I U x : ↥(I.ideal (W Z₀ U))) : Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1)) = (show (OZ π Z₀).obj U.1 from x.1) := rfl

theorem kappa_symm_coe (U : V.affineOpens) (y : ↥(I.ideal (W Z₀ U))) :
    (((kappa π Z₀ I U).symm y : (KI π Z₀ I).obj U.1).1 : Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1)) = y.1 := rfl

theorem idealKernelModule_res_coe {U U' : V.affineOpens} (h : U.1 ≤ U'.1) (x : (KI π Z₀ I).obj U'.1) :
    ((((KI π Z₀ I).res h x).1 : (OZ π Z₀).obj U.1) : Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1)) =
      (redSub Z₀).presheaf.map (homOfLE (W_le Z₀ h)).op ((x.1 : (OZ π Z₀).obj U'.1) : Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U'.1)) :=
  _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq_monoidalV2.EulerCharacteristicTwistStep.idealKernelModule_res_coe π Z₀ I h x

theorem subschemeStructureModule_supportedIn_properties : (OZ π Z₀).IsCoherent ∧ (OZ π Z₀).IsQuasicoherent ∧
    (OZ π Z₀).SupportedIn ⟨Set.range (redι Z₀).base, (redι Z₀).isClosedEmbedding.isClosed_range⟩ :=
  isCoherent_isQuasicoherent_supportedIn_pushforwardUnit π (redι Z₀)

theorem idealSubschemeStructureModule_supportedIn_properties : (IdealSubschemeStructureModule π Z₀ I).IsCoherent ∧ (IdealSubschemeStructureModule π Z₀ I).IsQuasicoherent ∧
    (IdealSubschemeStructureModule π Z₀ I).SupportedIn ⟨Set.range (ιI Z₀ I).base, (ιI Z₀ I).isClosedEmbedding.isClosed_range⟩ :=
  isCoherent_isQuasicoherent_supportedIn_pushforwardUnit π (ιI Z₀ I)

theorem idealKernelModule_isCoherent_and_isQuasicoherent [IsProper π] : (KI π Z₀ I).IsCoherent ∧ (KI π Z₀ I).IsQuasicoherent :=
  _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq_monoidalV2.EulerCharacteristicTwistStep.idealKernelModule_isCoherent_and_isQuasicoherent π Z₀ I

def YI : Closeds V := ⟨Set.range (ιI Z₀ I).base, (ιI Z₀ I).isClosedEmbedding.isClosed_range⟩

theorem idealSupport_le : YI Z₀ I ≤ Z₀ :=
  _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq_monoidalV2.EulerCharacteristicTwistStep.idealSupport_le Z₀ I

theorem idealSupport_lt_of_isIntegral (hZint : IsIntegral (redSub Z₀)) (hI : I ≠ ⊥) : YI Z₀ I < Z₀ :=
  _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq_monoidalV2.EulerCharacteristicTwistStep.idealSupport_lt_of_isIntegral Z₀ I hZint hI

theorem exists_affine_nonempty (hZ₀ : (Z₀ : Set V).Nonempty) : ∃ O : (redSub Z₀).affineOpens, Nonempty O.1 :=
  _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq_monoidalV2.EulerCharacteristicTwistStep.exists_affine_nonempty Z₀ hZ₀

theorem ne_bot_of_ideal_ne_bot (O : (redSub Z₀).affineOpens) (h : I.ideal O ≠ ⊥) : I ≠ ⊥ := by
  rintro rfl
  exact h rfl

end Setup

section Theta

variable {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) (Z₀ : Closeds V)
variable (L : V.Modules) (hLi : Scheme.Modules.IsInvertible L)

attribute [local instance] subschemeSectionsAlgebra

open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_isReduced_range_eq_of_isClosed_of_mul_mem.GoodReductionJacobian.RelativeGroupLaw.ClosedSubmonoidC2 (redSub redι)
noncomputable abbrev M : (redSub Z₀).Modules := (Scheme.Modules.pullback (redι Z₀)).obj L

noncomputable def eta (U : V.Opens) (s : Γ(L, U)) : Γ(M Z₀ L, redι Z₀ ⁻¹ᵁ U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (redι Z₀)).unit.app L).app U s

theorem map_eta {U U' : V.Opens} (h : U ≤ U') (s : Γ(L, U')) :
    (M Z₀ L).presheaf.map (homOfLE ((Opens.map (redι Z₀).base).monotone h)).op (eta Z₀ L U' s) =
      eta Z₀ L U (L.presheaf.map (homOfLE h).op s) :=
  _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq_monoidalV2.EulerCharacteristicTwistStep.map_eta Z₀ L h s

variable (I J : (redSub Z₀).IdealSheafData)
  (e : ∀ O : (redSub Z₀).affineOpens, ↥(I.ideal O) ⊗[Γ(redSub Z₀, O.1)] Γ(M Z₀ L, O.1) ≃ₗ[Γ(redSub Z₀, O.1)] ↥(J.ideal O))
  (β : ∀ U : V.affineOpens,
    Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1) ⊗[Γ(V, U.1)] Γ(L, U.1) ≃ₗ[Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1)] Γ(M Z₀ L, redι Z₀ ⁻¹ᵁ U.1))

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq_monoidalV2.EulerCharacteristicTwistStep (tau)
noncomputable def twistIso (n : ℕ) (U : V.affineOpens) :
    ↥(I.ideal (W Z₀ U)) ⊗[Γ(V, U.1)] Γ(L.tensorPow (n + 1), U.1) ≃ₗ[Γ(V, U.1)]
      ↥(J.ideal (W Z₀ U)) ⊗[Γ(V, U.1)] Γ(L.tensorPow n, U.1) :=
  (TensorProduct.congr (LinearEquiv.refl _ _) (tau L hLi n U).symm).trans <|
  (TensorProduct.congr (LinearEquiv.refl _ _) (TensorProduct.comm _ _ _)).trans <|
  (TensorProduct.assoc Γ(V, U.1) _ _ _).symm.trans <|
  TensorProduct.congr
    ((((TensorProduct.AlgebraTensorModule.cancelBaseChange Γ(V, U.1) Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1)
        Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U.1) ↥(I.ideal (W Z₀ U)) Γ(L, U.1)).symm.trans
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _) (β U))).trans (e (W Z₀ U))).restrictScalars Γ(V, U.1))
    (LinearEquiv.refl _ _)

theorem twistIso_tmul (n : ℕ) (U : V.affineOpens) (a : ↥(I.ideal (W Z₀ U))) (y : Γ(L.tensorPow n, U.1)) (s : Γ(L, U.1)) :
    twistIso Z₀ L hLi I J e β n U (a ⊗ₜ tau L hLi n U (y ⊗ₜ s)) = e (W Z₀ U) (a ⊗ₜ β U (1 ⊗ₜ s)) ⊗ₜ y :=
  _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq_monoidalV2.EulerCharacteristicTwistStep.twistIso_tmul Z₀ L hLi I J e β n U a y s

noncomputable def Theta (n : ℕ) (U : V.affineOpens) :
    ((KI π Z₀ I).twist (L.tensorPow (n + 1))).obj U.1 ≃ₗ[Γ(V, U.1)] ((KI π Z₀ J).twist (L.tensorPow n)).obj U.1 :=
  (TensorProduct.congr (kappa π Z₀ I U) (LinearEquiv.refl Γ(V, U.1) Γ(L.tensorPow (n + 1), U.1))).trans <|
  (twistIso Z₀ L hLi I J e β n U).trans
  (TensorProduct.congr (kappa π Z₀ J U) (LinearEquiv.refl Γ(V, U.1) Γ(L.tensorPow n, U.1))).symm

theorem Theta_tmul (n : ℕ) (U : V.affineOpens) (x : (KI π Z₀ I).obj U.1) (y : Γ(L.tensorPow n, U.1)) (s : Γ(L, U.1)) :
    Theta π Z₀ L hLi I J e β n U
        ((x ⊗ₜ[Γ(V, U.1)] tau L hLi n U (y ⊗ₜ s) : (KI π Z₀ I).obj U.1 ⊗[Γ(V, U.1)] Γ(L.tensorPow (n + 1), U.1))) =
      (((kappa π Z₀ J U).symm (e (W Z₀ U) (kappa π Z₀ I U x ⊗ₜ β U (1 ⊗ₜ s)))) ⊗ₜ[Γ(V, U.1)] y :
        (KI π Z₀ J).obj U.1 ⊗[Γ(V, U.1)] Γ(L.tensorPow n, U.1)) :=
  _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq_monoidalV2.EulerCharacteristicTwistStep.Theta_tmul π Z₀ L hLi I J e β n U x y s

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq_monoidalV2.EulerCharacteristicTwistStep (map_tau_tmul)
noncomputable def ThetaHom (n : ℕ)
    (henat : ∀ (O O' : (redSub Z₀).affineOpens) (h : (O' : (redSub Z₀).Opens) ≤ O) (a : ↥(I.ideal O)) (m : Γ(M Z₀ L, O)),
      (redSub Z₀).presheaf.map (homOfLE h).op (e O (a ⊗ₜ m) : Γ(redSub Z₀, O)) =
        e O' (⟨(redSub Z₀).presheaf.map (homOfLE h).op a, I.ideal_le_comap_ideal h a.2⟩ ⊗ₜ
          (M Z₀ L).presheaf.map (homOfLE h).op m))
    (hβ : ∀ (U : V.affineOpens) (s : Γ(L, U.1)), β U (1 ⊗ₜ s) = eta Z₀ L U.1 s) :
    AffHom ((KI π Z₀ I).twist (L.tensorPow (n + 1))) ((KI π Z₀ J).twist (L.tensorPow n)) where
  app U :=
    { toFun := Theta π Z₀ L hLi I J e β n U
      map_add' := fun a b => map_add _ a b
      map_smul' := fun r t => map_smul (Theta π Z₀ L hLi I J e β n U)
        ((Scheme.TwoAffineOpenCover.algebraOfHom π U.1).algebraMap r) t }
  app_smul U a t := map_smul (Theta π Z₀ L hLi I J e β n U) a t
  naturality {U U'} h := by
    refine LinearMap.ext fun t => ?_
    show Theta π Z₀ L hLi I J e β n U (((KI π Z₀ I).twist (L.tensorPow (n + 1))).res h t) =
      ((KI π Z₀ J).twist (L.tensorPow n)).res h (Theta π Z₀ L hLi I J e β n U' t)

    set Φ : (KI π Z₀ I).obj U'.1 ⊗[Γ(V, U'.1)] Γ(L.tensorPow (n + 1), U'.1) → ((KI π Z₀ J).twist (L.tensorPow n)).obj U.1 :=
      fun t => Theta π Z₀ L hLi I J e β n U (((KI π Z₀ I).twist (L.tensorPow (n + 1))).res h t) with hΦ
    set Ψ : (KI π Z₀ I).obj U'.1 ⊗[Γ(V, U'.1)] Γ(L.tensorPow (n + 1), U'.1) → ((KI π Z₀ J).twist (L.tensorPow n)).obj U.1 :=
      fun t => ((KI π Z₀ J).twist (L.tensorPow n)).res h (Theta π Z₀ L hLi I J e β n U' t) with hΨ
    have hΦ0 : Φ 0 = 0 := by
      show Theta π Z₀ L hLi I J e β n U (((KI π Z₀ I).twist (L.tensorPow (n + 1))).res h
        (0 : ((KI π Z₀ I).twist (L.tensorPow (n + 1))).obj U'.1)) = 0
      rw [map_zero, map_zero]
    have hΨ0 : Ψ 0 = 0 := by
      show ((KI π Z₀ J).twist (L.tensorPow n)).res h (Theta π Z₀ L hLi I J e β n U'
        (0 : ((KI π Z₀ I).twist (L.tensorPow (n + 1))).obj U'.1)) = 0
      rw [map_zero, map_zero]
    have hΦa : ∀ a b, Φ (a + b) = Φ a + Φ b := fun a b => by
      simp only [hΦ]
      erw [LinearMap.map_add, LinearEquiv.map_add]
    have hΨa : ∀ a b, Ψ (a + b) = Ψ a + Ψ b := fun a b => by
      simp only [hΨ]
      erw [LinearEquiv.map_add, LinearMap.map_add]
    suffices H : ∀ t' : (KI π Z₀ I).obj U'.1 ⊗[Γ(V, U'.1)] Γ(L.tensorPow (n + 1), U'.1), Φ t' = Ψ t' from H t
    intro t'
    induction t' using TensorProduct.induction_on with
    | zero => rw [hΦ0, hΨ0]
    | add a b ha hb => rw [hΦa, hΨa, ha, hb]
    | tmul x m =>
      obtain ⟨w, rfl⟩ := (tau L hLi n U').surjective m
      induction w using TensorProduct.induction_on with
      | zero => rw [map_zero, TensorProduct.tmul_zero, hΦ0, hΨ0]
      | add a b ha hb => rw [map_add, TensorProduct.tmul_add, hΦa, hΨa, ha, hb]
      | tmul y s =>
        simp only [hΦ, hΨ]

        rw [Theta_tmul]

        have eL : ((KI π Z₀ I).twist (L.tensorPow (n + 1))).res h
              ((x ⊗ₜ[Γ(V, U'.1)] tau L hLi n U' (y ⊗ₜ s) :
                (KI π Z₀ I).obj U'.1 ⊗[Γ(V, U'.1)] Γ(L.tensorPow (n + 1), U'.1))) =
            (((KI π Z₀ I).res h x) ⊗ₜ[Γ(V, U.1)]
              (L.tensorPow (n + 1)).presheaf.map (homOfLE h).op (tau L hLi n U' (y ⊗ₜ s)) :
                (KI π Z₀ I).obj U.1 ⊗[Γ(V, U.1)] Γ(L.tensorPow (n + 1), U.1)) := rfl
        rw [eL, map_tau_tmul, Theta_tmul]

        have eR : ((KI π Z₀ J).twist (L.tensorPow n)).res h
              ((((kappa π Z₀ J U').symm (e (W Z₀ U') (kappa π Z₀ I U' x ⊗ₜ β U' (1 ⊗ₜ s)))) ⊗ₜ[Γ(V, U'.1)] y :
                (KI π Z₀ J).obj U'.1 ⊗[Γ(V, U'.1)] Γ(L.tensorPow n, U'.1))) =
            (((KI π Z₀ J).res h ((kappa π Z₀ J U').symm (e (W Z₀ U') (kappa π Z₀ I U' x ⊗ₜ β U' (1 ⊗ₜ s))))) ⊗ₜ[Γ(V, U.1)]
              (L.tensorPow n).presheaf.map (homOfLE h).op y :
                (KI π Z₀ J).obj U.1 ⊗[Γ(V, U.1)] Γ(L.tensorPow n, U.1)) := rfl
        rw [eR]
        congr 1
        refine Subtype.ext ?_
        have e1 := idealKernelModule_res_coe π Z₀ J h ((kappa π Z₀ J U').symm (e (W Z₀ U') (kappa π Z₀ I U' x ⊗ₜ β U' (1 ⊗ₜ s))))
        have e2 := kappa_symm_coe π Z₀ J U (e (W Z₀ U) (kappa π Z₀ I U ((KI π Z₀ I).res h x) ⊗ₜ
          β U (1 ⊗ₜ L.presheaf.map (homOfLE h).op s)))
        refine Eq.symm (e1.trans (Eq.trans ?_ e2.symm))
        rw [kappa_symm_coe, henat (W Z₀ U') (W Z₀ U) (W_le Z₀ h), hβ, hβ, map_eta]
        have ex : (⟨(redSub Z₀).presheaf.map (homOfLE (W_le Z₀ h)).op ((kappa π Z₀ I U' x : ↥(I.ideal (W Z₀ U'))) :
              Γ(redSub Z₀, redι Z₀ ⁻¹ᵁ U'.1)), I.ideal_le_comap_ideal (W_le Z₀ h) (kappa π Z₀ I U' x).2⟩ :
              ↥(I.ideal (W Z₀ U))) = kappa π Z₀ I U ((KI π Z₀ I).res h x) :=
          Subtype.ext (idealKernelModule_res_coe π Z₀ I h x).symm
        rw [ex]

theorem ThetaHom_bijective (n : ℕ) (henat) (hβ) (U : V.affineOpens) :
    Function.Bijective ((ThetaHom π Z₀ L hLi I J e β n henat hβ).app U) :=
  (Theta π Z₀ L hLi I J e β n U).bijective

end Theta

section Main

variable {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) [IsProper π]
  (K : V.OrderedAffineCover) (L : V.Modules)
  (hL : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
    Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
  (Z₀ : Closeds V) (hZ₀ : (Z₀ : Set V).Nonempty)
  (hint : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme)

attribute [local instance] subschemeSectionsAlgebra

include hL hZ₀ hint in
theorem main :
    ∃ (Y₁ Y₂ : Closeds V) (G₁ G₂ : OModulePresheaf π),
      Y₁ < Z₀ ∧ Y₂ < Z₀ ∧
      G₁.IsCoherent ∧ G₁.IsQuasicoherent ∧ G₁.SupportedIn Y₁ ∧
      G₂.IsCoherent ∧ G₂.IsQuasicoherent ∧ G₂.SupportedIn Y₂ ∧
      ∀ n : ℕ,
        ((OZ π Z₀).twist (L.tensorPow (n + 1))).eulerChar K - ((OZ π Z₀).twist (L.tensorPow n)).eulerChar K =
        (G₁.twist (L.tensorPow (n + 1))).eulerChar K - (G₂.twist (L.tensorPow n)).eulerChar K :=
  _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq_monoidalV2.EulerCharacteristicTwistStep.main π K L hL Z₀ hZ₀ hint

end Main

end EulerCharacteristicTwistStep

theorem _root_.AlgebraicGeometry.OModulePresheaf.exists_eulerChar_twist_pushforwardUnit_succ_sub_eq
    {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) [IsProper π]
    (K : V.OrderedAffineCover) (L : V.Modules)
    (hL : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (Z₀ : Closeds V) (hZ₀ : (Z₀ : Set V).Nonempty)
    (hint : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme) :
    ∃ (Y₁ Y₂ : Closeds V) (G₁ G₂ : OModulePresheaf π),
      Y₁ < Z₀ ∧ Y₂ < Z₀ ∧
      G₁.IsCoherent ∧ G₁.IsQuasicoherent ∧ G₁.SupportedIn Y₁ ∧
      G₂.IsCoherent ∧ G₂.IsQuasicoherent ∧ G₂.SupportedIn Y₂ ∧
      ∀ n : ℕ,
        ((OModulePresheaf.pushforwardUnit π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι).twist
              (L.tensorPow (n + 1))).eulerChar K -
          ((OModulePresheaf.pushforwardUnit π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι).twist
              (L.tensorPow n)).eulerChar K =
        (G₁.twist (L.tensorPow (n + 1))).eulerChar K - (G₂.twist (L.tensorPow n)).eulerChar K :=
  EulerCharacteristicTwistStep.main π K L hL Z₀ hZ₀ hint
end S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq
end FermatProofs
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_polynomial_forall_eulerChar_twist_tensorPow_eq
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU
attribute [-instance] AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Polynomial AlgebraicGeometry.Polynomial TopologicalSpace"
open scoped TensorProduct

namespace EulerCharacteristicDatum

p2m_export "EulerCharacteristicDatum" "ext"

end EulerCharacteristicDatum

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_polynomial_forall_eulerChar_twist_tensorPow_eq_monoidalV2 (EulerCharacteristicDatum.card)
theorem _root_.AlgebraicGeometry.OModulePresheaf.exists_polynomial_forall_eulerChar_twist_tensorPow_eq
    {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) [IsProper π]
    (K : V.OrderedAffineCover) (G : OModulePresheaf π)
    (hc : G.IsCoherent) (hq : G.IsQuasicoherent)
    (Y : TopologicalSpace.Closeds V) (hY : G.SupportedIn Y)
    (d : ℕ) (hd : topologicalKrullDim Y ≤ d)
    (L : V.Modules)
    (hL : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)) :
    ∃ p : Polynomial ℚ, p.natDegree ≤ d ∧
      ∀ n : ℕ, ((G.twist (L.tensorPow n)).eulerChar K : ℚ) = p.eval (n : ℚ) :=
  EulerCharacteristicDatum.card π K L hL G hc hq Y hY d hd
end S_AlgebraicGeometry_OModulePresheaf_exists_polynomial_forall_eulerChar_twist_tensorPow_eq
end FermatProofs
end

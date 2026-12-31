import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.IsCurveOver
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.PlaceCompletion
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.WeilOfKaehler
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Algebra.AdicCompletionLocalRing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.AlgebraicCurves.ResidueTheoremRationalFunctions

set_option autoImplicit false
set_option maxHeartbeats 1600000

set_option autoImplicit false

noncomputable section

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

instance HasSeparableResidue.of_perfectField [PerfectField K]
    [∀ v : Place K F, v.FiniteResidue] : HasSeparableResidue K F where
  trace_ne_zero v :=
    haveI : Module.Finite K v.ResidueField := Place.FiniteResidue.finite
    Algebra.trace_ne_zero K v.ResidueField

instance HasSeparableResidue.of_perfectField_of_isCurveOver [PerfectField K]
    [IsCurveOver K F] : HasSeparableResidue K F :=
  HasSeparableResidue.of_perfectField

end AlgebraicCurve

end

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section

open Polynomial IntermediateField

namespace ModularCurve.PlaceOrderAuxFirst

universe u v

end ModularCurve.PlaceOrderAuxFirst

end

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero IsLocalRing
open scoped Polynomial

namespace AlgebraicCurve

namespace Place

end Place

namespace Place

section Restrict

variable {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F'] [Algebra F F'] [Algebra K F] [IsScalarTower K F F']
  [Algebra.IsIntegral F F'] (w : Place K F')

def restrictSubringHom : (w.restrict F).toValuationSubring →+* w.toValuationSubring :=
  RingHom.codRestrict
    ((algebraMap F F').comp (w.restrict F).toValuationSubring.subtype)
    w.toValuationSubring.toSubring
    fun x => x.2

instance instIsLocalHom_restrictSubringHom : IsLocalHom (w.restrictSubringHom (F := F)) := by
  constructor
  intro a ha

  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp ha
  have hb' : algebraMap F F' (a : F) * (b : F') = 1 := by
    exact congrArg Subtype.val hb
  have ha0 : (a : F) ≠ 0 := by
    rintro h0
    rw [h0, map_zero, zero_mul] at hb'
    exact zero_ne_one hb'

  have hbeq : (b : F') = algebraMap F F' (a : F)⁻¹ := by
    rw [map_inv₀]
    exact eq_inv_of_mul_eq_one_right (by linear_combination hb')

  have hmem : (a : F)⁻¹ ∈ (w.restrict F).toValuationSubring := by
    show algebraMap F F' (a : F)⁻¹ ∈ w.toValuationSubring
    exact hbeq ▸ b.2
  exact isUnit_iff_exists_inv.mpr
    ⟨⟨(a : F)⁻¹, hmem⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩

def residueFieldMapRestrict : (w.restrict F).ResidueField →+* w.ResidueField :=
  IsLocalRing.ResidueField.map (w.restrictSubringHom (F := F))

instance instAlgebra_restrictResidueField : Algebra (w.restrict F).ResidueField w.ResidueField :=
  (w.residueFieldMapRestrict (F := F)).toAlgebra

theorem algebraMap_residueField_residue (x : (w.restrict F).toValuationSubring) :
    algebraMap (w.restrict F).ResidueField w.ResidueField
        (IsLocalRing.residue _ x)
      = IsLocalRing.residue _ (w.restrictSubringHom x) :=
  IsLocalRing.ResidueField.map_residue _ _

instance instIsScalarTower_restrictResidueField : IsScalarTower K (w.restrict F).ResidueField w.ResidueField := by
  refine IsScalarTower.of_algebraMap_eq fun a => ?_
  show IsLocalRing.residue _ (algebraMap K w.toValuationSubring a)
      = algebraMap (w.restrict F).ResidueField w.ResidueField
          (IsLocalRing.residue _ (algebraMap K (w.restrict F).toValuationSubring a))
  rw [algebraMap_residueField_residue]
  congr 1
  ext
  show algebraMap K F' a = algebraMap F F' (algebraMap K F a)
  rw [IsScalarTower.algebraMap_apply K F F']

end Restrict

end Place
end AlgebraicCurve

end

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero Module IsLocalRing

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace Place

variable (v : Place K F)

def uniformizerSubring : v.toValuationSubring :=
  (IsDiscreteValuationRing.exists_irreducible v.toValuationSubring).choose

@[simp]
theorem coe_uniformizerSubring : (v.uniformizerSubring : F) = v.uniformizer := rfl

theorem irreducible_uniformizerSubring : Irreducible v.uniformizerSubring :=
  (IsDiscreteValuationRing.exists_irreducible v.toValuationSubring).choose_spec

private theorem ord_nonneg_of_mem {f : F} (hf : f ∈ v.toValuationSubring) : 0 ≤ v.ord f :=
  _root_.AlgebraicCurve.Place.ord_nonneg_of_mem_placeCompletionAux v hf

private theorem mem_of_ord_nonneg {f : F} (hf : f ≠ 0) (h : 0 ≤ v.ord f) :
    f ∈ v.toValuationSubring := _root_.AlgebraicCurve.Place.mem_of_ord_nonneg_localResidueAux v hf h

private theorem mem_iff_ord_nonneg {f : F} (hf : f ≠ 0) :
    f ∈ v.toValuationSubring ↔ 0 ≤ v.ord f :=
  ⟨v.ord_nonneg_of_mem, v.mem_of_ord_nonneg hf⟩

theorem uniformizerSubring_mem_maximalIdeal :
    v.uniformizerSubring ∈ IsLocalRing.maximalIdeal v.toValuationSubring :=
  (IsLocalRing.mem_maximalIdeal _).mpr v.irreducible_uniformizerSubring.not_isUnit

@[simp]
theorem mem_simplePoleSubmodule {f : F} :
    f ∈ v.simplePoleSubmodule ↔ v.uniformizer * f ∈ v.toValuationSubring := Iff.rfl

end Place

instance instHasLocalResidue : HasLocalResidue K F where
  exists_data v := ⟨v.localResidueDataOfExtend⟩

variable [HasCanonicalLocalResidueKStar K F]

end AlgebraicCurve

end

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero Module IsLocalRing

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace Place

variable (v : Place K F)

@[simp]
theorem mem_poleSubmodule {n : ℕ} {f : F} :
    f ∈ v.poleSubmodule n ↔ v.uniformizer ^ n * f ∈ v.toValuationSubring := Iff.rfl

@[simp]
theorem poleSubmodule_one : v.poleSubmodule 1 = v.simplePoleSubmodule := by
  ext f; simp [mem_poleSubmodule, mem_simplePoleSubmodule]

theorem iSup_poleSubmodule_eq_top : ⨆ n, v.poleSubmodule n = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rcases eq_or_ne f 0 with rfl | hf0
  · exact Submodule.mem_iSup_of_mem 0 (zero_mem _)
  · refine Submodule.mem_iSup_of_mem (-v.ord f).toNat ?_
    rw [v.mem_poleSubmodule_iff_ord hf0]
    have h := Int.self_le_toNat (-v.ord f)
    omega

theorem localResidueData_agree_on_simplePole (R₁ R₂ : v.LocalResidueData) {f : F}
    (hf : f ∈ v.simplePoleSubmodule) : R₁.res f = R₂.res f := by
  rw [R₁.res_simplePole f hf, R₂.res_simplePole f hf]

end Place

end AlgebraicCurve

end

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero Module IsLocalRing

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace Place

variable (v : Place K F)

end Place

namespace Place

variable (v : Place K F)

end Place

end AlgebraicCurve

end

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero Module IsLocalRing

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace Place

variable (v : Place K F)

end Place

namespace Place

variable (v : Place K F)

theorem CanonicalLocalResidueDataK.res_laurentRecK (R : v.CanonicalLocalResidueDataK)
    {n : ℕ} (hn : 1 ≤ n) (f : F) (c : K) :
    R.res (f - (algebraMap K F c) * (v.uniformizer ^ (n + 1))⁻¹) = R.res f := by
  rw [map_sub, R.res_algebraMap_mul_uniformizer_pow_inv v hn c, sub_zero]

end Place

end AlgebraicCurve

end

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero Module IsLocalRing

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace Place

variable (v : Place K F)

end Place

instance instHasCanonicalLocalResidueK : HasCanonicalLocalResidueK K F where
  exists_data v := ⟨v.canonicalLocalResidueDataKOfExtend⟩

namespace Place

variable (v : Place K F)

theorem canonicalLocalResidueDataK_agree_on_poleSubmodule_of_surj
    (hsurj : Function.Surjective (algebraMap K v.ResidueField))
    (R₁ R₂ : v.CanonicalLocalResidueDataK) (n : ℕ) {f : F} (hf : f ∈ v.poleSubmodule n) :
    R₁.res f = R₂.res f := by
  induction n generalizing f with
  | zero =>
    have hf' : f ∈ v.toValuationSubring := by
      rwa [show f ∈ v.toValuationSubring ↔ (f ∈ (v.poleSubmodule 0 : Set F))
        from (v.coe_poleSubmodule_zero ▸ Iff.rfl)]
    rw [R₁.res_of_mem f hf', R₂.res_of_mem f hf']
  | succ n ih =>
    rcases Nat.lt_or_ge n 1 with hn | hn
    ·
      interval_cases n
      exact v.localResidueData_agree_on_simplePole R₁.toLocalResidueData R₂.toLocalResidueData
        (v.poleSubmodule_one ▸ hf)
    ·
      obtain ⟨c, hc⟩ := hsurj (v.laurentTailCoeff (n + 1) ⟨f, hf⟩)
      have hclift : IsLocalRing.residue _ (algebraMap K v.toValuationSubring c)
          = v.laurentTailCoeff (n + 1) ⟨f, hf⟩ := by
        rw [← hc, IsScalarTower.algebraMap_apply K v.toValuationSubring v.ResidueField,
          IsLocalRing.ResidueField.algebraMap_eq]
      have hrem : f - (algebraMap K F c) * (v.uniformizer ^ (n + 1))⁻¹ ∈ v.poleSubmodule n := by
        have := v.laurentTail_remainder_mem_poleSubmodule hf hclift
        rwa [v.coe_algebraMap] at this
      rw [← R₁.res_laurentRecK v hn f c, ← R₂.res_laurentRecK v hn f c, ih hrem]

end Place

end AlgebraicCurve

end

set_option autoImplicit false

noncomputable section

open IsDedekindDomain WithZero Module IsLocalRing

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace Place

variable (v : Place K F)

structure CoefficientFieldSection where

  lift : v.ResidueField →ₐ[K] v.toValuationSubring

  residue_lift : ∀ a, IsLocalRing.residue _ (lift a) = a

structure CanonicalLocalResidueDataS (σ : v.CoefficientFieldSection)
    extends v.LocalResidueData where

  res_higherPoleSectionMonomial : ∀ (n : ℕ), 1 ≤ n → ∀ a : v.ResidueField,
    res ((σ.lift a : F) * (v.uniformizer ^ (n + 1))⁻¹) = 0

end Place

end AlgebraicCurve

end

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000

noncomputable section

open IsDedekindDomain WithZero IsLocalRing Polynomial

namespace ModularCurve.OrderAtPlace₂

open AlgebraicCurve

end ModularCurve.OrderAtPlace₂

end

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option maxRecDepth 8000

noncomputable section

open IsDedekindDomain WithZero Module IsLocalRing

namespace ModularCurve.Ldgr35Cs

open AlgebraicCurve

end ModularCurve.Ldgr35Cs

end

set_option autoImplicit false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000

noncomputable section

open IsDedekindDomain WithZero IsLocalRing Polynomial

namespace ModularCurve.Ldgr36Si

open AlgebraicCurve

end ModularCurve.Ldgr36Si

end

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option maxRecDepth 8000

noncomputable section

open IsDedekindDomain WithZero Module IsLocalRing

namespace ModularCurve.Ldgr36Rc

open AlgebraicCurve
open ModularCurve.Ldgr35Cs
open ModularCurve.OrderAtPlace₂

end ModularCurve.Ldgr36Rc

end

set_option autoImplicit false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option maxRecDepth 8000

noncomputable section

open IsDedekindDomain WithZero Module IsLocalRing

namespace ModularCurve.PlaceCompletion₃

open AlgebraicCurve
open ModularCurve.Ldgr36Si
open ModularCurve.Ldgr36Rc
open ModularCurve.Ldgr35Cs

section CompletionCarrier

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.ModularCurve.PlaceCompletion₃ (completionResidueMap placeRingCompletion)
structure CompletionResidueSection (v : Place K F) where

  lift : v.ResidueField →ₐ[K] placeRingCompletion v

  residueHat_lift : ∀ a, completionResidueMap v (lift a) = a

end CompletionCarrier

end ModularCurve.PlaceCompletion₃

end

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

open IsDedekindDomain WithZero Module IsLocalRing Polynomial

namespace AlgebraicCurveBasic

open AlgebraicCurve
open ModularCurve.PlaceCompletion₃ ModularCurve.PlaceOrderAuxFirst

open scoped Polynomial

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

end AlgebraicCurveBasic

end

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option maxRecDepth 8000

noncomputable section

open IsLocalRing Polynomial

open scoped Polynomial

namespace ModularCurve.CompletionEvaluation

open AlgebraicCurve ModularCurve.PlaceCompletion₃

section Carrier

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem t3_eq_uniformizer_mul_of_mem_maximalIdeal (v : Place K F)
    {w : v.toValuationSubring} (hw : w ∈ maximalIdeal v.toValuationSubring) :
    ∃ u : v.toValuationSubring, w = v.uniformizerSubring * u := by
  rw [v.irreducible_uniformizerSubring.maximalIdeal_eq, Ideal.mem_span_singleton] at hw
  exact hw

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.ModularCurve.PlaceCompletion₃ (completionResidueMap placeRingCompletion)
theorem t3_exists_uniformizer_factor (v : Place K F)
    {x : placeRingCompletion v} (hx : completionResidueMap v x = 0) (n : ℕ) :
    ∃ u : v.toValuationSubring,
      AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) n
        (x - algebraMap v.toValuationSubring (placeRingCompletion v) v.uniformizerSubring
          * algebraMap v.toValuationSubring (placeRingCompletion v) u) = 0 :=
  _root_.FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.ModularCurve.CompletionEvaluation.t3_exists_uniformizer_factor v hx n

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.ModularCurve.CompletionEvaluation (t3_evalₐ_succ_mul_eq_zero t3_evalₐ_zero_depth)
theorem t3_sigma_taylor_expansion (v : Place K F)
    (S : CompletionResidueSection v) (n : ℕ) (x : placeRingCompletion v) :
    ∃ a : ℕ → v.ResidueField,
      AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) n
        (x - ∑ i ∈ Finset.range n, S.lift (a i)
          * algebraMap v.toValuationSubring (placeRingCompletion v)
              v.uniformizerSubring ^ i) = 0 := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => 0, t3_evalₐ_zero_depth _ _⟩
  | succ n ih =>
    have hres : completionResidueMap v (x - S.lift (completionResidueMap v x)) = 0 := by
      rw [map_sub, S.residueHat_lift, sub_self]
    obtain ⟨u, hu⟩ := t3_exists_uniformizer_factor v hres (n + 1)
    obtain ⟨a, ha⟩ := ih (algebraMap v.toValuationSubring (placeRingCompletion v) u)
    have hshift := t3_evalₐ_succ_mul_eq_zero
      (maximalIdeal v.toValuationSubring) v.uniformizerSubring_mem_maximalIdeal ha
    refine ⟨fun i => Nat.rec (motive := fun _ => v.ResidueField)
      (completionResidueMap v x) (fun j _ => a j) i, ?_⟩
    rw [Finset.sum_range_succ']
    show AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) (n + 1)
        (x - ((∑ i ∈ Finset.range n, S.lift (a i)
            * algebraMap v.toValuationSubring (placeRingCompletion v)
                v.uniformizerSubring ^ (i + 1))
          + S.lift (completionResidueMap v x)
            * algebraMap v.toValuationSubring (placeRingCompletion v)
                v.uniformizerSubring ^ 0)) = 0
    have hsum : ∑ i ∈ Finset.range n, S.lift (a i)
          * algebraMap v.toValuationSubring (placeRingCompletion v)
              v.uniformizerSubring ^ (i + 1)
        = algebraMap v.toValuationSubring (placeRingCompletion v) v.uniformizerSubring
          * ∑ i ∈ Finset.range n, S.lift (a i)
            * algebraMap v.toValuationSubring (placeRingCompletion v)
                v.uniformizerSubring ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, pow_zero, mul_one]
    have hdecomp : x - (algebraMap v.toValuationSubring (placeRingCompletion v)
            v.uniformizerSubring
          * ∑ i ∈ Finset.range n, S.lift (a i)
            * algebraMap v.toValuationSubring (placeRingCompletion v)
                v.uniformizerSubring ^ i
          + S.lift (completionResidueMap v x))
        = (x - S.lift (completionResidueMap v x)
            - algebraMap v.toValuationSubring (placeRingCompletion v)
                v.uniformizerSubring
              * algebraMap v.toValuationSubring (placeRingCompletion v) u)
          + algebraMap v.toValuationSubring (placeRingCompletion v) v.uniformizerSubring
            * (algebraMap v.toValuationSubring (placeRingCompletion v) u
              - ∑ i ∈ Finset.range n, S.lift (a i)
                * algebraMap v.toValuationSubring (placeRingCompletion v)
                    v.uniformizerSubring ^ i) := by
      ring
    rw [hdecomp, map_add, hu, hshift, add_zero]

end Carrier

end ModularCurve.CompletionEvaluation

end

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option maxRecDepth 8000

noncomputable section

open IsDedekindDomain WithZero Module IsLocalRing Polynomial

namespace AlgebraicCurveNotions

open AlgebraicCurve
open ModularCurve.PlaceCompletion₃ ModularCurve.Ldgr35Cs

open scoped Polynomial

end AlgebraicCurveNotions

end

set_option autoImplicit false
set_option maxHeartbeats 800000

open AlgebraicCurve ModularCurve.PlaceCompletion₃ Polynomial IntermediateField AlgebraicCurveBasic AlgebraicCurveNotions

namespace ModularCurve.ResidueFieldSection

section GenericSection

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurveNotions (completionResidueAlgHom)
open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.ModularCurve.PlaceCompletion₃ (completionResidueMap placeRingCompletion)
open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.ModularCurve.ResidueFieldSection (residueFieldAdjoinRootEquiv residueFieldAdjoinRootEquiv_root)
noncomputable def sectionOfPrimitiveRoot {ᾱ : v.ResidueField} (hint : IsIntegral K ᾱ)
    (htop : K⟮ᾱ⟯ = ⊤) (αhat : placeRingCompletion v)
    (hroot : (aeval αhat) (minpoly K ᾱ) = 0)
    (hres : completionResidueMap v αhat = ᾱ) :
    CompletionResidueSection v where
  lift :=
    (AdjoinRoot.liftAlgHom (minpoly K ᾱ) (Algebra.ofId K (placeRingCompletion v)) αhat
      (by rw [aeval_def] at hroot; exact hroot)).comp
      (residueFieldAdjoinRootEquiv v hint htop).symm.toAlgHom
  residueHat_lift a := by

    have hres' : completionResidueMap v αhat
        = residueFieldAdjoinRootEquiv v hint htop (AdjoinRoot.root (minpoly K ᾱ)) :=
      hres.trans (residueFieldAdjoinRootEquiv_root v hint htop).symm
    have hkey : (completionResidueAlgHom v).comp
          (AdjoinRoot.liftAlgHom (minpoly K ᾱ) (Algebra.ofId K (placeRingCompletion v)) αhat
            (by rw [aeval_def] at hroot; exact hroot))
        = (residueFieldAdjoinRootEquiv v hint htop).toAlgHom := by
      refine AdjoinRoot.algHom_ext ?_
      rw [AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root]
      exact hres'
    have h1 := DFunLike.congr_fun hkey ((residueFieldAdjoinRootEquiv v hint htop).symm a)
    rw [AlgHom.comp_apply] at h1
    have h2 : (residueFieldAdjoinRootEquiv v hint htop).toAlgHom
        ((residueFieldAdjoinRootEquiv v hint htop).symm a) = a :=
      (residueFieldAdjoinRootEquiv v hint htop).apply_symm_apply a
    exact h1.trans h2

end GenericSection

end ModularCurve.ResidueFieldSection

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option maxRecDepth 8000

noncomputable section

open IsDedekindDomain IsLocalRing Polynomial

open scoped Polynomial

namespace AlgebraicCurveConstructions

open AlgebraicCurve
open ModularCurve.PlaceCompletion₃ ModularCurve.CompletionEvaluation
open AlgebraicCurveNotions

section Calculus

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.ModularCurve.PlaceCompletion₃ (placeRingCompletion)
theorem t2_evalDepth_of_uniformizer_mul (v : Place K F) {n : ℕ}
    {z : placeRingCompletion v}
    (h : AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) (n + 1)
        (algebraMap v.toValuationSubring (placeRingCompletion v)
            v.uniformizerSubring * z) = 0) :
    AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) n z = 0 :=
  _root_.FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurveConstructions.t2_evalDepth_of_uniformizer_mul v h

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.ModularCurve.CompletionEvaluation (t3_residueHat_congr_of_depth_one)
open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.ModularCurve.PlaceCompletion₃ (completionResidueMap)
theorem t2_lift_eq_zero_of_depth_one (v : Place K F)
    (S : CompletionResidueSection v) {c : v.ResidueField}
    (h : AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) 1 (S.lift c) = 0) :
    c = 0 := by
  have hres : completionResidueMap v (S.lift c) = completionResidueMap v 0 :=
    t3_residueHat_congr_of_depth_one v (by rw [h, map_zero])
  rwa [S.residueHat_lift, map_zero] at hres

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.ModularCurve.CompletionEvaluation (t3_evalₐ_factor t3_evalₐ_succ_mul_eq_zero t3_evalₐ_zero_depth)
theorem t2_taylor_coeff_eq_zero_of_depth (v : Place K F)
    (S : CompletionResidueSection v) :
    ∀ (n : ℕ) (a : ℕ → v.ResidueField),
      AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) n
        (∑ i ∈ Finset.range n, S.lift (a i)
          * algebraMap v.toValuationSubring (placeRingCompletion v)
              v.uniformizerSubring ^ i) = 0 →
      ∀ i < n, a i = 0 := by
  intro n
  induction n with
  | zero => intro a _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro a h
    have hsplit : (∑ i ∈ Finset.range (n + 1), S.lift (a i)
          * algebraMap v.toValuationSubring (placeRingCompletion v)
              v.uniformizerSubring ^ i)
        = algebraMap v.toValuationSubring (placeRingCompletion v) v.uniformizerSubring
            * (∑ i ∈ Finset.range n, S.lift (a (i + 1))
              * algebraMap v.toValuationSubring (placeRingCompletion v)
                  v.uniformizerSubring ^ i)
          + S.lift (a 0) := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have hfac1 := t3_evalₐ_factor (maximalIdeal v.toValuationSubring)
      (show 1 ≤ n + 1 by omega)
      (∑ i ∈ Finset.range (n + 1), S.lift (a i)
        * algebraMap v.toValuationSubring (placeRingCompletion v)
            v.uniformizerSubring ^ i)
    rw [h, map_zero] at hfac1
    have hT1 : AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) 1
        (algebraMap v.toValuationSubring (placeRingCompletion v) v.uniformizerSubring
          * (∑ i ∈ Finset.range n, S.lift (a (i + 1))
            * algebraMap v.toValuationSubring (placeRingCompletion v)
                v.uniformizerSubring ^ i)) = 0 :=
      t3_evalₐ_succ_mul_eq_zero (maximalIdeal v.toValuationSubring)
        v.uniformizerSubring_mem_maximalIdeal
        (t3_evalₐ_zero_depth (maximalIdeal v.toValuationSubring) _)
    have h1 : AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) 1
        (S.lift (a 0)) = 0 := by
      have h1' := hfac1.symm
      rw [hsplit, map_add, hT1, zero_add] at h1'
      exact h1'
    have ha0 : a 0 = 0 := t2_lift_eq_zero_of_depth_one v S h1
    have hT : AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) n
        (∑ i ∈ Finset.range n, S.lift (a (i + 1))
          * algebraMap v.toValuationSubring (placeRingCompletion v)
              v.uniformizerSubring ^ i) = 0 := by
      apply t2_evalDepth_of_uniformizer_mul v
      have h' := h
      rw [hsplit, ha0, map_zero, add_zero] at h'
      exact h'
    have hrec := ih (fun j => a (j + 1)) hT
    intro i hi
    cases i with
    | zero => exact ha0
    | succ j => exact hrec j (Nat.lt_of_succ_lt_succ hi)

end Calculus

end AlgebraicCurveConstructions

end

set_option autoImplicit false
set_option maxHeartbeats 1600000

open Polynomial IsLocalRing AlgebraicCurve
open ModularCurve.PlaceCompletion₃ ModularCurve.CompletionEvaluation AlgebraicCurveConstructions AlgebraicCurveBasic
open ModularCurve.ResidueFieldSection

namespace ModularCurve.CanonicalLocalResidue

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem maximalIdeal_fg (v : Place K F) :
    (maximalIdeal v.toValuationSubring).FG :=
  IsNoetherian.noetherian _

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurveBasic (t1_isAdicComplete_maximalIdealHat)
open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.ModularCurve.PlaceCompletion₃ (placeRingCompletion)
theorem isAdicComplete_map (v : Place K F) :
    IsAdicComplete
        ((maximalIdeal v.toValuationSubring).map
          (algebraMap v.toValuationSubring (placeRingCompletion v)))
        (placeRingCompletion v) :=
  t1_isAdicComplete_maximalIdealHat v

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.ModularCurve.PlaceCompletion₃ (completionResidueMap completionResidueMap_algebraMap)
theorem residueHat_surjective (v : Place K F) :
    Function.Surjective (completionResidueMap v) := fun y => by
  obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective (R := v.toValuationSubring) y
  exact ⟨algebraMap v.toValuationSubring (placeRingCompletion v) x,
    (completionResidueMap_algebraMap v x).trans hx⟩

theorem ker_residueHat (v : Place K F) :
    RingHom.ker (completionResidueMap v)
      = (maximalIdeal v.toValuationSubring).map
          (algebraMap v.toValuationSubring (placeRingCompletion v)) := by
  apply le_antisymm
  · intro x hx
    have hx0 : completionResidueMap v x = 0 := RingHom.mem_ker.mp hx
    have htop : ((maximalIdeal v.toValuationSubring) ^ 1 • ⊤ :
        Ideal v.toValuationSubring) = (maximalIdeal v.toValuationSubring) ^ 1 := by
      ext a; simp
    have h2 : AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) 1 x = 0 := by
      have hfac : Ideal.Quotient.factor
          (show (maximalIdeal v.toValuationSubring) ^ 1
              ≤ maximalIdeal v.toValuationSubring by simp)
          (AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) 1 x) = 0 :=
        (AdicCompletion.factorₐ_evalₐ_one
          (I := maximalIdeal v.toValuationSubring) x).trans hx0
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective
        (AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) 1 x)
      rw [← hy, Ideal.Quotient.factor_mk] at hfac
      rw [← hy, Ideal.Quotient.eq_zero_iff_mem, pow_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hfac
    have h4 : Ideal.quotientEquivAlgOfEq v.toValuationSubring htop
        (AdicCompletion.eval (maximalIdeal v.toValuationSubring)
          v.toValuationSubring 1 x) = 0 := h2
    have h3 : AdicCompletion.eval (maximalIdeal v.toValuationSubring)
        v.toValuationSubring 1 x = 0 :=
      (Ideal.quotientEquivAlgOfEq v.toValuationSubring htop).injective
        (h4.trans (map_zero _).symm)
    have h6 : x ∈ ((maximalIdeal v.toValuationSubring) ^ 1 • ⊤ :
        Submodule v.toValuationSubring (placeRingCompletion v)) := by
      rw [AdicCompletion.pow_smul_top_eq_ker_eval (maximalIdeal_fg v)]
      exact LinearMap.mem_ker.mpr h3
    rw [pow_one, Ideal.smul_top_eq_map] at h6
    simpa using h6
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker, completionResidueMap_algebraMap]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha

theorem map_isMaximal (v : Place K F) :
    ((maximalIdeal v.toValuationSubring).map
        (algebraMap v.toValuationSubring (placeRingCompletion v))).IsMaximal := by
  rw [← ker_residueHat v]
  exact RingHom.ker_isMaximal_of_surjective _ (residueHat_surjective v)

instance isLocalRing_completion (v : Place K F) :
    IsLocalRing (placeRingCompletion v) := by
  have := map_isMaximal v
  have := isAdicComplete_map v
  exact isLocalRing_of_isAdicComplete_maximal
    ((maximalIdeal v.toValuationSubring).map
      (algebraMap v.toValuationSubring (placeRingCompletion v)))

theorem ker_residueHat_eq_maximalIdeal (v : Place K F) :
    RingHom.ker (completionResidueMap v)
      = maximalIdeal (placeRingCompletion v) := by
  rw [ker_residueHat v]
  exact (IsLocalRing.eq_maximalIdeal (map_isMaximal v))

theorem hensel_unique (v : Place K F) {p : K[X]} (hsep : p.Separable)
    {α β : placeRingCompletion v}
    (hα : aeval α p = 0) (hβ : aeval β p = 0)
    (hres : completionResidueMap v α = completionResidueMap v β) : α = β := by
  have := isLocalRing_completion v
  set f := p.map (algebraMap K (placeRingCompletion v)) with hf
  have hevalα : f.eval α = 0 := by rw [hf, eval_map, ← aeval_def]; exact hα
  have hevalβ : f.eval β = 0 := by rw [hf, eval_map, ← aeval_def]; exact hβ

  set φ := (AdicCompletion.evalOneₐ (maximalIdeal v.toValuationSubring)).restrictScalars K
    with hφ
  have hφeq : ∀ z, φ z = completionResidueMap v z := fun z => rfl

  have hsub0 : completionResidueMap v (α - β) = 0 := by rw [map_sub, hres, sub_self]
  have hmem : (α - β) ∈ maximalIdeal (placeRingCompletion v) := by
    rw [← ker_residueHat_eq_maximalIdeal v]; exact RingHom.mem_ker.mpr hsub0
  have hnu : ¬ IsUnit (α - β) := fun hu => notMem_maximalIdeal.mpr hu hmem

  have hfderiv : f.derivative.eval α = aeval α (derivative p) := by
    rw [hf, derivative_map, eval_map, ← aeval_def]
  have hαroot : aeval (completionResidueMap v α) p = 0 := by
    have h := Polynomial.aeval_algHom_apply φ α p
    rw [hφeq, hφeq, hα, map_zero] at h
    exact h
  have hderivbar : aeval (completionResidueMap v α) (derivative p) ≠ 0 :=
    hsep.aeval_derivative_ne_zero hαroot
  have hunit : IsUnit (f.derivative.eval α) := by
    rw [← notMem_maximalIdeal, ← ker_residueHat_eq_maximalIdeal v, RingHom.mem_ker, hfderiv]
    intro hk
    apply hderivbar
    have h := Polynomial.aeval_algHom_apply φ α (derivative p)
    rw [hφeq, hφeq] at h
    exact h.trans hk
  exact eq_of_eval_eq_zero_of_not_isUnit_sub hevalα hevalβ hnu hunit

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.ModularCurve.ResidueFieldSection (residueFieldAdjoinRootEquiv residueFieldAdjoinRootEquiv_root)
theorem section_unique (v : Place K F)
    [FiniteDimensional K v.ResidueField] [Algebra.IsSeparable K v.ResidueField]
    (S S' : CompletionResidueSection v) : S.lift = S'.lift := by
  obtain ⟨θ, htop⟩ := Field.exists_primitive_element K v.ResidueField
  have hint : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  have hsep : (minpoly K θ).Separable := Algebra.IsSeparable.isSeparable K θ
  have hroot : ∀ (T : CompletionResidueSection v),
      aeval (T.lift θ) (minpoly K θ) = 0 := by
    intro T
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hθ : S.lift θ = S'.lift θ :=
    hensel_unique v hsep (hroot S) (hroot S')
      ((S.residueHat_lift θ).trans (S'.residueHat_lift θ).symm)

  have hcomp : S.lift.comp (residueFieldAdjoinRootEquiv v hint htop).toAlgHom
      = S'.lift.comp (residueFieldAdjoinRootEquiv v hint htop).toAlgHom := by
    refine AdjoinRoot.algHom_ext ?_
    have hr : (residueFieldAdjoinRootEquiv v hint htop).toAlgHom
        (AdjoinRoot.root (minpoly K θ)) = θ := residueFieldAdjoinRootEquiv_root v hint htop
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hr]
    exact hθ
  refine AlgHom.ext (fun a => ?_)
  obtain ⟨b, rfl⟩ := (residueFieldAdjoinRootEquiv v hint htop).surjective a
  have hb := DFunLike.congr_fun hcomp b
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] using hb

noncomputable def aCoeff (v : Place K F) (S : CompletionResidueSection v)
    (n : ℕ) (x : placeRingCompletion v) : v.ResidueField :=
  (Classical.choose (t3_sigma_taylor_expansion v S (n + 1) x)) n

theorem aCoeff_section_indep (v : Place K F)
    [FiniteDimensional K v.ResidueField] [Algebra.IsSeparable K v.ResidueField]
    (S S' : CompletionResidueSection v) (n : ℕ) (x : placeRingCompletion v) :
    aCoeff v S n x = aCoeff v S' n x := by
  have hlift : S.lift = S'.lift := section_unique v S S'
  have ha := Classical.choose_spec (t3_sigma_taylor_expansion v S (n + 1) x)
  have ha' := Classical.choose_spec (t3_sigma_taylor_expansion v S' (n + 1) x)
  set a := Classical.choose (t3_sigma_taylor_expansion v S (n + 1) x) with ha_def
  set a' := Classical.choose (t3_sigma_taylor_expansion v S' (n + 1) x) with ha'_def

  have ha'' : AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) (n + 1)
      (x - ∑ i ∈ Finset.range (n + 1), S.lift (a' i)
        * algebraMap v.toValuationSubring (placeRingCompletion v)
            v.uniformizerSubring ^ i) = 0 := by
    simpa only [← hlift] using ha'

  have key : AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) (n + 1)
      (∑ i ∈ Finset.range (n + 1), S.lift ((fun i => a' i - a i) i)
        * algebraMap v.toValuationSubring (placeRingCompletion v)
            v.uniformizerSubring ^ i) = 0 := by
    have e1 : (∑ i ∈ Finset.range (n + 1), S.lift (a' i - a i)
          * algebraMap v.toValuationSubring (placeRingCompletion v)
              v.uniformizerSubring ^ i)
        = (x - ∑ i ∈ Finset.range (n + 1), S.lift (a i)
            * algebraMap v.toValuationSubring (placeRingCompletion v)
                v.uniformizerSubring ^ i)
          - (x - ∑ i ∈ Finset.range (n + 1), S.lift (a' i)
            * algebraMap v.toValuationSubring (placeRingCompletion v)
                v.uniformizerSubring ^ i) := by
      rw [Finset.sum_congr rfl
        (fun i _ => by rw [map_sub, sub_mul]), Finset.sum_sub_distrib]
      ring
    rw [e1, map_sub, ha, ha'', sub_zero]
  have hzero := t2_taylor_coeff_eq_zero_of_depth v S (n + 1)
    (fun i => a' i - a i) key n (Nat.lt_succ_self n)
  have han : a n = a' n := (sub_eq_zero.mp hzero).symm
  simp only [aCoeff, ← ha_def, ← ha'_def]
  exact han

end ModularCurve.CanonicalLocalResidue

set_option autoImplicit false
set_option maxHeartbeats 1600000

open Polynomial IsLocalRing AlgebraicCurve
open ModularCurve.PlaceCompletion₃ ModularCurve.CompletionEvaluation AlgebraicCurveConstructions AlgebraicCurveBasic
open ModularCurve.ResidueFieldSection

namespace ModularCurve.CanonicalLocalResidue

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.ModularCurve.CompletionEvaluation (t3_residueHat_congr_of_depth_one)
open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.ModularCurve.PlaceCompletion₃ (completionResidueMap placeRingCompletion)
theorem aCoeff_zero (v : Place K F) (S : CompletionResidueSection v)
    (x : placeRingCompletion v) :
    aCoeff v S 0 x = completionResidueMap v x := by
  have ha := Classical.choose_spec (t3_sigma_taylor_expansion v S 1 x)
  set a := Classical.choose (t3_sigma_taylor_expansion v S 1 x) with ha_def
  rw [Finset.sum_range_one, pow_zero, mul_one] at ha
  have hres : completionResidueMap v (x - S.lift (a 0)) = completionResidueMap v 0 :=
    t3_residueHat_congr_of_depth_one v (by rw [ha, map_zero])
  rw [map_sub, S.residueHat_lift, map_zero, sub_eq_zero] at hres
  simp only [aCoeff, ← ha_def]
  exact hres.symm

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.ModularCurve.CompletionEvaluation (t3_evalDepth_add)
theorem aCoeff_add (v : Place K F) (S : CompletionResidueSection v) (m : ℕ)
    (x y : placeRingCompletion v) :
    aCoeff v S m (x + y) = aCoeff v S m x + aCoeff v S m y := by
  have hx := Classical.choose_spec (t3_sigma_taylor_expansion v S (m + 1) x)
  have hy := Classical.choose_spec (t3_sigma_taylor_expansion v S (m + 1) y)
  have hxy := Classical.choose_spec (t3_sigma_taylor_expansion v S (m + 1) (x + y))
  set ax := Classical.choose (t3_sigma_taylor_expansion v S (m + 1) x) with hax_def
  set ay := Classical.choose (t3_sigma_taylor_expansion v S (m + 1) y) with hay_def
  set axy := Classical.choose (t3_sigma_taylor_expansion v S (m + 1) (x + y))
    with haxy_def
  have hsum : AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) (m + 1)
      ((x + y) - ∑ i ∈ Finset.range (m + 1), S.lift ((fun i => ax i + ay i) i)
        * algebraMap v.toValuationSubring (placeRingCompletion v)
            v.uniformizerSubring ^ i) = 0 := by
    have e : (x + y) - ∑ i ∈ Finset.range (m + 1), S.lift (ax i + ay i)
          * algebraMap v.toValuationSubring (placeRingCompletion v)
              v.uniformizerSubring ^ i
        = (x - ∑ i ∈ Finset.range (m + 1), S.lift (ax i)
            * algebraMap v.toValuationSubring (placeRingCompletion v)
                v.uniformizerSubring ^ i)
          + (y - ∑ i ∈ Finset.range (m + 1), S.lift (ay i)
            * algebraMap v.toValuationSubring (placeRingCompletion v)
                v.uniformizerSubring ^ i) := by
      rw [Finset.sum_congr rfl (fun i _ => by rw [map_add, add_mul]),
        Finset.sum_add_distrib]
      ring
    rw [e, t3_evalDepth_add, hx, hy, add_zero]
  have key : AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) (m + 1)
      (∑ i ∈ Finset.range (m + 1), S.lift ((fun i => (ax i + ay i) - axy i) i)
        * algebraMap v.toValuationSubring (placeRingCompletion v)
            v.uniformizerSubring ^ i) = 0 := by
    have e1 : (∑ i ∈ Finset.range (m + 1), S.lift ((ax i + ay i) - axy i)
          * algebraMap v.toValuationSubring (placeRingCompletion v)
              v.uniformizerSubring ^ i)
        = ((x + y) - ∑ i ∈ Finset.range (m + 1), S.lift (axy i)
            * algebraMap v.toValuationSubring (placeRingCompletion v)
                v.uniformizerSubring ^ i)
          - ((x + y) - ∑ i ∈ Finset.range (m + 1), S.lift (ax i + ay i)
            * algebraMap v.toValuationSubring (placeRingCompletion v)
                v.uniformizerSubring ^ i) := by
      rw [Finset.sum_congr rfl (fun i _ => by rw [map_sub, sub_mul]),
        Finset.sum_sub_distrib]
      ring
    rw [e1, map_sub, hxy, hsum, sub_zero]
  have hzero := t2_taylor_coeff_eq_zero_of_depth v S (m + 1)
    (fun i => (ax i + ay i) - axy i) key m (Nat.lt_succ_self m)
  have han : axy m = ax m + ay m := (sub_eq_zero.mp hzero).symm
  simp only [aCoeff, ← hax_def, ← hay_def, ← haxy_def]
  exact han

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.ModularCurve.CompletionEvaluation (t3_evalDepth_mul)
theorem aCoeff_smul (v : Place K F) (S : CompletionResidueSection v) (m : ℕ) (c : K)
    (x : placeRingCompletion v) :
    aCoeff v S m (algebraMap K (placeRingCompletion v) c * x)
      = algebraMap K v.ResidueField c * aCoeff v S m x := by
  have hx := Classical.choose_spec (t3_sigma_taylor_expansion v S (m + 1) x)
  have hcx := Classical.choose_spec (t3_sigma_taylor_expansion v S (m + 1)
    (algebraMap K (placeRingCompletion v) c * x))
  set ax := Classical.choose (t3_sigma_taylor_expansion v S (m + 1) x) with hax_def
  set acx := Classical.choose (t3_sigma_taylor_expansion v S (m + 1)
    (algebraMap K (placeRingCompletion v) c * x)) with hacx_def
  have hsmul : AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) (m + 1)
      ((algebraMap K (placeRingCompletion v) c * x)
        - ∑ i ∈ Finset.range (m + 1),
            S.lift ((fun i => algebraMap K v.ResidueField c * ax i) i)
          * algebraMap v.toValuationSubring (placeRingCompletion v)
              v.uniformizerSubring ^ i) = 0 := by
    have e : (algebraMap K (placeRingCompletion v) c * x)
          - ∑ i ∈ Finset.range (m + 1), S.lift (algebraMap K v.ResidueField c * ax i)
            * algebraMap v.toValuationSubring (placeRingCompletion v)
                v.uniformizerSubring ^ i
        = algebraMap K (placeRingCompletion v) c
          * (x - ∑ i ∈ Finset.range (m + 1), S.lift (ax i)
              * algebraMap v.toValuationSubring (placeRingCompletion v)
                  v.uniformizerSubring ^ i) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hlift : S.lift (algebraMap K v.ResidueField c * ax i)
          = algebraMap K (placeRingCompletion v) c * S.lift (ax i) := by
        rw [← Algebra.smul_def c (ax i), map_smul, Algebra.smul_def]
      rw [hlift, mul_assoc]
    rw [e, t3_evalDepth_mul, hx, mul_zero]
  have key : AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) (m + 1)
      (∑ i ∈ Finset.range (m + 1),
          S.lift ((fun i => algebraMap K v.ResidueField c * ax i - acx i) i)
        * algebraMap v.toValuationSubring (placeRingCompletion v)
            v.uniformizerSubring ^ i) = 0 := by
    have e1 : (∑ i ∈ Finset.range (m + 1),
            S.lift (algebraMap K v.ResidueField c * ax i - acx i)
          * algebraMap v.toValuationSubring (placeRingCompletion v)
              v.uniformizerSubring ^ i)
        = ((algebraMap K (placeRingCompletion v) c * x)
            - ∑ i ∈ Finset.range (m + 1), S.lift (acx i)
              * algebraMap v.toValuationSubring (placeRingCompletion v)
                  v.uniformizerSubring ^ i)
          - ((algebraMap K (placeRingCompletion v) c * x)
            - ∑ i ∈ Finset.range (m + 1), S.lift (algebraMap K v.ResidueField c * ax i)
              * algebraMap v.toValuationSubring (placeRingCompletion v)
                  v.uniformizerSubring ^ i) := by
      rw [Finset.sum_congr rfl (fun i _ => by rw [map_sub, sub_mul]),
        Finset.sum_sub_distrib]
      ring
    rw [e1, map_sub, hcx, hsmul, sub_zero]
  have hzero := t2_taylor_coeff_eq_zero_of_depth v S (m + 1)
    (fun i => algebraMap K v.ResidueField c * ax i - acx i) key m (Nat.lt_succ_self m)
  have han : acx m = algebraMap K v.ResidueField c * ax m := (sub_eq_zero.mp hzero).symm
  simp only [aCoeff, ← hax_def, ← hacx_def]
  exact han

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.ModularCurve.CompletionEvaluation (t3_evalₐ_succ_mul_eq_zero)
theorem aCoeff_shift (v : Place K F) (S : CompletionResidueSection v) (n : ℕ)
    (x : placeRingCompletion v) :
    aCoeff v S (n + 1)
        (algebraMap v.toValuationSubring (placeRingCompletion v) v.uniformizerSubring * x)
      = aCoeff v S n x := by
  have ha := Classical.choose_spec (t3_sigma_taylor_expansion v S (n + 1) x)
  have hpx := Classical.choose_spec (t3_sigma_taylor_expansion v S (n + 2)
    (algebraMap v.toValuationSubring (placeRingCompletion v) v.uniformizerSubring * x))
  set a := Classical.choose (t3_sigma_taylor_expansion v S (n + 1) x) with ha_def
  set b := Classical.choose (t3_sigma_taylor_expansion v S (n + 2)
    (algebraMap v.toValuationSubring (placeRingCompletion v) v.uniformizerSubring * x))
    with hb_def

  set c : ℕ → v.ResidueField :=
    fun i => Nat.rec (motive := fun _ => v.ResidueField) 0 (fun j _ => a j) i with hc_def

  have hshift : AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) (n + 2)
      ((algebraMap v.toValuationSubring (placeRingCompletion v) v.uniformizerSubring * x)
        - ∑ i ∈ Finset.range (n + 2), S.lift (c i)
          * algebraMap v.toValuationSubring (placeRingCompletion v)
              v.uniformizerSubring ^ i) = 0 := by
    have hmul := t3_evalₐ_succ_mul_eq_zero (maximalIdeal v.toValuationSubring)
      v.uniformizerSubring_mem_maximalIdeal ha
    have e : (algebraMap v.toValuationSubring (placeRingCompletion v) v.uniformizerSubring * x)
          - ∑ i ∈ Finset.range (n + 2), S.lift (c i)
            * algebraMap v.toValuationSubring (placeRingCompletion v)
                v.uniformizerSubring ^ i
        = algebraMap v.toValuationSubring (placeRingCompletion v) v.uniformizerSubring
          * (x - ∑ i ∈ Finset.range (n + 1), S.lift (a i)
              * algebraMap v.toValuationSubring (placeRingCompletion v)
                  v.uniformizerSubring ^ i) := by
      have hc0 : c 0 = 0 := rfl
      have hcs : ∀ i, c (i + 1) = a i := fun _ => rfl
      rw [Finset.sum_range_succ', hc0, map_zero, zero_mul, add_zero, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hcs i, pow_succ]
      ring
    rw [e]
    exact hmul

  have key : AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) (n + 2)
      (∑ i ∈ Finset.range (n + 2), S.lift ((fun i => c i - b i) i)
        * algebraMap v.toValuationSubring (placeRingCompletion v)
            v.uniformizerSubring ^ i) = 0 := by
    have e1 : (∑ i ∈ Finset.range (n + 2), S.lift (c i - b i)
          * algebraMap v.toValuationSubring (placeRingCompletion v)
              v.uniformizerSubring ^ i)
        = ((algebraMap v.toValuationSubring (placeRingCompletion v) v.uniformizerSubring * x)
            - ∑ i ∈ Finset.range (n + 2), S.lift (b i)
              * algebraMap v.toValuationSubring (placeRingCompletion v)
                  v.uniformizerSubring ^ i)
          - ((algebraMap v.toValuationSubring (placeRingCompletion v) v.uniformizerSubring * x)
            - ∑ i ∈ Finset.range (n + 2), S.lift (c i)
              * algebraMap v.toValuationSubring (placeRingCompletion v)
                  v.uniformizerSubring ^ i) := by
      rw [Finset.sum_congr rfl (fun i _ => by rw [map_sub, sub_mul]),
        Finset.sum_sub_distrib]
      ring
    rw [e1, map_sub, hpx, hshift, sub_zero]
  have hzero := t2_taylor_coeff_eq_zero_of_depth v S (n + 2)
    (fun i => c i - b i) key (n + 1) (Nat.lt_succ_self (n + 1))
  have hcn : c (n + 1) = a n := rfl
  have hbn : b (n + 1) = a n := by
    have := sub_eq_zero.mp hzero
    rw [hcn] at this
    exact this.symm
  simp only [aCoeff, ← ha_def, ← hb_def]
  exact hbn

theorem aCoeff_shift_pow (v : Place K F) (S : CompletionResidueSection v) (n k : ℕ)
    (x : placeRingCompletion v) :
    aCoeff v S (n + k)
        ((algebraMap v.toValuationSubring (placeRingCompletion v) v.uniformizerSubring) ^ k
          * x)
      = aCoeff v S n x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (algebraMap v.toValuationSubring (placeRingCompletion v)
          v.uniformizerSubring) ^ (k + 1) * x
        = algebraMap v.toValuationSubring (placeRingCompletion v) v.uniformizerSubring
          * ((algebraMap v.toValuationSubring (placeRingCompletion v)
                v.uniformizerSubring) ^ k * x) := by
      rw [pow_succ]; ring
    rw [show n + (k + 1) = (n + k) + 1 from by omega, hstep, aCoeff_shift, ih]

theorem aCoeff_one_eq_zero (v : Place K F) (S : CompletionResidueSection v)
    {n : ℕ} (hn : 1 ≤ n) : aCoeff v S n 1 = 0 := by
  have hc := Classical.choose_spec (t3_sigma_taylor_expansion v S (n + 1) 1)
  set cc := Classical.choose (t3_sigma_taylor_expansion v S (n + 1) 1) with hcc_def

  set e : ℕ → v.ResidueField := fun i => if i = 0 then 1 else 0 with he_def
  have hesum : (∑ i ∈ Finset.range (n + 1), S.lift (e i)
      * algebraMap v.toValuationSubring (placeRingCompletion v)
          v.uniformizerSubring ^ i) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [he_def]
    · intro i _ hi; simp [he_def, hi]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hevalid : AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) (n + 1)
      ((1 : placeRingCompletion v) - ∑ i ∈ Finset.range (n + 1), S.lift (e i)
        * algebraMap v.toValuationSubring (placeRingCompletion v)
            v.uniformizerSubring ^ i) = 0 := by
    rw [hesum, sub_self, map_zero]
  have key : AdicCompletion.evalₐ (maximalIdeal v.toValuationSubring) (n + 1)
      (∑ i ∈ Finset.range (n + 1), S.lift ((fun i => e i - cc i) i)
        * algebraMap v.toValuationSubring (placeRingCompletion v)
            v.uniformizerSubring ^ i) = 0 := by
    have e1 : (∑ i ∈ Finset.range (n + 1), S.lift (e i - cc i)
          * algebraMap v.toValuationSubring (placeRingCompletion v)
              v.uniformizerSubring ^ i)
        = ((1 : placeRingCompletion v) - ∑ i ∈ Finset.range (n + 1), S.lift (cc i)
            * algebraMap v.toValuationSubring (placeRingCompletion v)
                v.uniformizerSubring ^ i)
          - ((1 : placeRingCompletion v) - ∑ i ∈ Finset.range (n + 1), S.lift (e i)
            * algebraMap v.toValuationSubring (placeRingCompletion v)
                v.uniformizerSubring ^ i) := by
      rw [Finset.sum_congr rfl (fun i _ => by rw [map_sub, sub_mul]),
        Finset.sum_sub_distrib]
      ring
    rw [e1, map_sub, hc, hevalid, sub_zero]
  have hzero := t2_taylor_coeff_eq_zero_of_depth v S (n + 1)
    (fun i => e i - cc i) key n (Nat.lt_succ_self n)
  have hen : e n = 0 := by simp [he_def, Nat.one_le_iff_ne_zero.mp hn]
  have : e n - cc n = 0 := hzero
  rw [hen, zero_sub, neg_eq_zero] at this
  simp only [aCoeff, ← hcc_def]
  exact this

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.ModularCurve.CanonicalLocalResidue (clearedHat)
noncomputable def resStar (v : Place K F) (S : CompletionResidueSection v) (f : F) :
    v.ResidueField :=
  aCoeff v S ((-v.ord f).toNat) (clearedHat v f (le_refl _))

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.ModularCurve.CanonicalLocalResidue (clearPow_mem)
theorem aCoeff_clearedHat_of_le (v : Place K F) (S : CompletionResidueSection v) (f : F)
    {N : ℕ} (hN : (-v.ord f).toNat ≤ N) :
    aCoeff v S N (clearedHat v f hN) = resStar v S f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  unfold clearedHat resStar
  have hfac : (⟨v.uniformizer ^ (((-v.ord f).toNat + k) + 1) * f,
        clearPow_mem v f hN⟩ : v.toValuationSubring)
      = v.uniformizerSubring ^ k
        * ⟨v.uniformizer ^ ((-v.ord f).toNat + 1) * f, clearPow_mem v f (le_refl _)⟩ := by
    apply Subtype.ext
    push_cast [v.coe_uniformizerSubring]
    ring
  rw [hfac, map_mul, map_pow]
  exact aCoeff_shift_pow v S ((-v.ord f).toNat) k _

theorem resStar_add (v : Place K F) (S : CompletionResidueSection v) (f g : F) :
    resStar v S (f + g) = resStar v S f + resStar v S g := by
  set N := (-v.ord f).toNat ⊔ (-v.ord g).toNat ⊔ (-v.ord (f + g)).toNat with hN
  have hf : (-v.ord f).toNat ≤ N := le_trans le_sup_left le_sup_left
  have hg : (-v.ord g).toNat ≤ N := le_trans le_sup_right le_sup_left
  have hfg : (-v.ord (f + g)).toNat ≤ N := le_sup_right
  rw [← aCoeff_clearedHat_of_le v S f hf, ← aCoeff_clearedHat_of_le v S g hg,
    ← aCoeff_clearedHat_of_le v S (f + g) hfg, ← aCoeff_add]
  congr 1
  unfold clearedHat
  rw [← map_add]
  congr 1
  apply Subtype.ext
  push_cast
  ring

theorem resStar_smul (v : Place K F) (S : CompletionResidueSection v) (c : K) (f : F) :
    resStar v S (c • f) = c • resStar v S f := by
  set N := (-v.ord (c • f)).toNat ⊔ (-v.ord f).toNat with hN
  have hcf : (-v.ord (c • f)).toNat ≤ N := le_sup_left
  have hf : (-v.ord f).toNat ≤ N := le_sup_right
  rw [← aCoeff_clearedHat_of_le v S (c • f) hcf, ← aCoeff_clearedHat_of_le v S f hf,
    Algebra.smul_def c (aCoeff v S N (clearedHat v f hf)), ← aCoeff_smul]
  congr 1
  unfold clearedHat
  rw [IsScalarTower.algebraMap_apply K v.toValuationSubring (placeRingCompletion v) c, ← map_mul]
  congr 1
  apply Subtype.ext
  push_cast [v.coe_algebraMap, Algebra.smul_def]
  ring

noncomputable def resStarₗ (v : Place K F) (S : CompletionResidueSection v) :
    F →ₗ[K] v.ResidueField where
  toFun := resStar v S
  map_add' := resStar_add v S
  map_smul' c f := by rw [RingHom.id_apply]; exact resStar_smul v S c f

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.ModularCurve.PlaceCompletion₃ (completionResidueMap_algebraMap)
theorem resStar_simplePole (v : Place K F) (S : CompletionResidueSection v) (f : F)
    (hf : v.uniformizer * f ∈ v.toValuationSubring) :
    resStar v S f = IsLocalRing.residue _ ⟨v.uniformizer * f, hf⟩ := by
  have hM : (-v.ord f).toNat ≤ 1 := by
    rcases eq_or_ne f 0 with rfl | hf0
    · rw [v.ord_zero]; simp
    · have hge : (0 : ℤ) ≤ v.ord (v.uniformizer * f) :=
        (v.mem_iff_ord_nonneg (mul_ne_zero v.uniformizer_ne_zero hf0)).mp hf
      rw [v.ord_mul v.uniformizer_ne_zero hf0, v.ord_uniformizer] at hge
      have := Int.self_le_toNat (-v.ord f)
      omega
  rw [← aCoeff_clearedHat_of_le v S f hM]
  unfold clearedHat
  have hfac : (⟨v.uniformizer ^ (1 + 1) * f, clearPow_mem v f hM⟩ : v.toValuationSubring)
      = v.uniformizerSubring * ⟨v.uniformizer * f, hf⟩ := by
    apply Subtype.ext
    push_cast [v.coe_uniformizerSubring]
    ring
  rw [hfac, map_mul, aCoeff_shift, aCoeff_zero, completionResidueMap_algebraMap]

theorem resStar_of_mem (v : Place K F) (S : CompletionResidueSection v) {f : F}
    (hf : f ∈ v.toValuationSubring) : resStar v S f = 0 := by
  rw [resStar_simplePole v S f (mul_mem v.uniformizer_mem hf), IsLocalRing.residue_eq_zero_iff]
  have : (⟨v.uniformizer * f, mul_mem v.uniformizer_mem hf⟩ : v.toValuationSubring)
      = v.uniformizerSubring * ⟨f, hf⟩ := Subtype.ext rfl
  rw [this]
  exact Ideal.mul_mem_right _ _ v.uniformizerSubring_mem_maximalIdeal

theorem resStar_higherPoleMonomial (v : Place K F) (S : CompletionResidueSection v)
    {n : ℕ} (hn : 1 ≤ n) : resStar v S (v.uniformizer ^ (n + 1))⁻¹ = 0 := by
  have hord : v.ord (v.uniformizer ^ (n + 1))⁻¹ = -((n : ℤ) + 1) := by
    rw [v.ord_inv, v.ord_uniformizer_pow]; push_cast; ring
  have hM : (-v.ord (v.uniformizer ^ (n + 1))⁻¹).toNat = n + 1 := by
    rw [hord]; simp
  have hle : (-v.ord (v.uniformizer ^ (n + 1))⁻¹).toNat ≤ n + 1 := le_of_eq hM
  rw [← aCoeff_clearedHat_of_le v S (v.uniformizer ^ (n + 1))⁻¹ hle]
  unfold clearedHat
  have hfac : (⟨v.uniformizer ^ ((n + 1) + 1) * (v.uniformizer ^ (n + 1))⁻¹,
        clearPow_mem v (v.uniformizer ^ (n + 1))⁻¹ hle⟩ : v.toValuationSubring)
      = v.uniformizerSubring := by
    apply Subtype.ext
    push_cast [v.coe_uniformizerSubring]
    rw [pow_succ, mul_right_comm, mul_inv_cancel₀ (v.uniformizer_pow_ne_zero (n + 1)), one_mul]
  rw [hfac]
  have : algebraMap v.toValuationSubring (placeRingCompletion v) v.uniformizerSubring
      = algebraMap v.toValuationSubring (placeRingCompletion v) v.uniformizerSubring * 1 := by
    rw [mul_one]
  rw [this, aCoeff_shift, aCoeff_one_eq_zero v S hn]

noncomputable def canonicalLocalResidueDataKStar (v : Place K F)
    (S : CompletionResidueSection v) : v.CanonicalLocalResidueDataK where
  res := resStarₗ v S
  res_of_mem _f hf := resStar_of_mem v S hf
  res_simplePole f hf := resStar_simplePole v S f hf
  res_higherPoleMonomial _n hn := resStar_higherPoleMonomial v S hn

end ModularCurve.CanonicalLocalResidue

set_option autoImplicit false
set_option maxHeartbeats 1600000

open Polynomial IsLocalRing AlgebraicCurve
open ModularCurve.PlaceCompletion₃ ModularCurve.ResidueFieldSection ModularCurve.CanonicalLocalResidue
open AlgebraicCurveBasic

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurveBasic (t1_exists_completion_root_of_residue_root)
theorem completionSection_nonempty_generic (v : Place K F)
    [FiniteDimensional K v.ResidueField] [Algebra.IsSeparable K v.ResidueField] :
    Nonempty (CompletionResidueSection v) := by
  obtain ⟨ᾱ, htop⟩ := Field.exists_primitive_element K v.ResidueField
  have hint : IsIntegral K ᾱ := Algebra.IsIntegral.isIntegral ᾱ
  have hmon : (minpoly K ᾱ).Monic := minpoly.monic hint
  have hsep : (minpoly K ᾱ).Separable := Algebra.IsSeparable.isSeparable K ᾱ
  have haevalbar : (aeval ᾱ) (minpoly K ᾱ) = 0 := minpoly.aeval K ᾱ
  obtain ⟨αhat, hαroot, hαres⟩ :=
    t1_exists_completion_root_of_residue_root v hmon hsep haevalbar
  exact ⟨sectionOfPrimitiveRoot v hint htop αhat hαroot hαres⟩

noncomputable instance instHasCanonicalLocalResidueKStar [IsCurveOver K F] [PerfectField K] :
    HasCanonicalLocalResidueKStar K F where
  dataKStar v :=
    haveI : FiniteDimensional K v.ResidueField := Place.FiniteResidue.finite
    haveI : Algebra.IsSeparable K v.ResidueField :=
      Algebra.IsAlgebraic.isSeparable_of_perfectField
    canonicalLocalResidueDataKStar v
      (Classical.choice (completionSection_nonempty_generic v))

theorem localResidue_eq_resStar [IsCurveOver K F] [PerfectField K] (v : Place K F)
    (S : CompletionResidueSection v) (f : F) :
    v.localResidue f = resStar v S f := by
  have : FiniteDimensional K v.ResidueField := Place.FiniteResidue.finite
  have : Algebra.IsSeparable K v.ResidueField :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  show resStar v (Classical.choice (completionSection_nonempty_generic v)) f = resStar v S f
  unfold resStar
  exact aCoeff_section_indep v _ S _ _

end AlgebraicCurve

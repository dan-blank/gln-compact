import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.TwoAffineCover
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.StructureSheafProper
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Algebra.Module.Projective
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.SmoothProperCurve
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRoch.GenusIsomorphismInvariance
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.SectionsFlat
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.CechDifferentialRankAlgebraicallyClosed
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.CurveModel.GenusUniqueness
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothCurves.FunctionFieldOfIsomorphism
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativePicard.PushforwardLocallyFree
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.TwoChartCech.TwoTermComplexBaseChange
namespace FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_finite_H0_H1_structureSheaf


universe u

namespace TwoChartCech
p2m_export "TwoChartCech" "Cover Sections Sections.cechDiff_apply Cover.lineBundle_r0_apply Cover.lineBundle_r1_apply"
namespace Sk1
p2m_open "TwoChartCech"

universe uR uK uC

variable {R : Type uR} [CommRing R]
variable {K0 K1 : Type uK} [AddCommGroup K0] [Module R K0] [AddCommGroup K1] [Module R K1]
variable {C0 C1 : Type uK} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]

end TwoChartCech.Sk1

open CategoryTheory AlgebraicGeometry in

theorem _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover.finite_H0_H1_structureSheaf {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover)
    (c : X ⟶ Spec (.of R)) [IsProper c] :
    Module.Finite R (𝒱.structureSheafSections c).H0 ∧ Module.Finite R (𝒱.structureSheafSections c).H1 := by
  obtain ⟨h0, h1⟩ := (AlgebraicGeometry.OModulePresheaf.cechFinite_toOrderedAffineCover_iff
    (OModulePresheaf.unit c) 𝒱).mp (OModulePresheaf.cechFinite_unit_of_isProper c 𝒱.toOrderedAffineCover)

  let S := (OModulePresheaf.unit c).twoChartSections 𝒱
  let T := 𝒱.structureSheafSections c
  let ι0 : S.M0 × S.M1 →ₗ[R] T.M0 × T.M1 :=
    { toFun := fun p => p, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let ι1 : S.M01 →ₗ[R] T.M01 :=
    { toFun := fun p => p, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have comm : T.cechDiff ∘ₗ ι0 = ι1 ∘ₗ S.cechDiff := by
    apply LinearMap.ext
    rintro ⟨x0, x1⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, TwoChartCech.Sections.cechDiff_apply,
      TwoChartCech.Sections.cechDiff_apply, TwoChartCech.Cover.lineBundle_r1_apply,
      TwoChartCech.Cover.lineBundle_r0_apply, Units.val_one, one_mul]
    rfl
  have hι0 : Function.Bijective ι0 := ⟨fun _ _ h => h, fun p => ⟨p, rfl⟩⟩
  have hι1 : Function.Bijective ι1 := ⟨fun _ _ h => h, fun p => ⟨p, rfl⟩⟩
  have := h0
  have := h1
  exact ⟨Module.Finite.equiv (LinearEquiv.ofBijective _
      (FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_toOrderedAffineCover_iff.TwoChartCech.kerMap_bijective_of_bijective S.cechDiff T.cechDiff ι0 ι1 comm hι0 hι1.1)),
    Module.Finite.equiv (LinearEquiv.ofBijective _
      (FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_toOrderedAffineCover_iff.TwoChartCech.cokerMap_bijective_of_bijective S.cechDiff T.cechDiff ι0 ι1 comm hι0.2 hι1))⟩
end S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_finite_H0_H1_structureSheaf
end FermatProofs
namespace FermatProofs.S_TwoChartCech_GrothendieckComplex_nonempty_of_isLocalRing


noncomputable section

open scoped TensorProduct

universe u

namespace TwoChartCech
p2m_export "TwoChartCech" "kerMapBaseChange cokerMapBaseChange GrothendieckComplex"
p2m_open "TwoChartCech"

namespace Truncation

variable {R : Type u} [CommRing R]

variable {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
variable (d : C0 →ₗ[R] C1) [Module.Finite R (C1 ⧸ LinearMap.range d)]

attribute [local simp] FermatProofs.S_TwoChartCech_exists_twoTermComplex_kerMapBaseChange_bijective.TwoChartCech.Truncation.dK_apply

attribute [local simp] FermatProofs.S_TwoChartCech_exists_twoTermComplex_kerMapBaseChange_bijective.TwoChartCech.Truncation.iota0_apply

open FermatProofs.S_TwoChartCech_exists_twoTermComplex_kerMapBaseChange_bijective.TwoChartCech.Truncation (K0 finite_K0 flat_K0)
theorem free_K0 [IsNoetherianRing R] [IsLocalRing R] [Module.Flat R C0] [Module.Flat R C1]
    [Module.Finite R (LinearMap.ker d)] : Module.Free R (K0 d) :=
  haveI := finite_K0 d; haveI := flat_K0 d
  Module.free_of_flat_of_isLocalRing

open FermatProofs.S_TwoChartCech_exists_twoTermComplex_kerMapBaseChange_bijective.TwoChartCech.Truncation (dK rank)
def model [IsNoetherianRing R] [IsLocalRing R] [Module.Flat R C0] [Module.Flat R C1]
    [Module.Finite R (LinearMap.ker d)] : CoherentBaseChange.TwoTermComplex.{u, u} R :=
  haveI := finite_K0 d; haveI := free_K0 d
  { C0 := K0 d, C1 := Fin (rank d) → R, d := dK d }

section BaseChange

variable (A : Type u) [CommRing A] [Algebra R A]

variable [Module.Flat R C1]

open FermatProofs.S_TwoChartCech_exists_twoTermComplex_kerMapBaseChange_bijective.TwoChartCech.Truncation (lift)
omit [Module.Flat R C1] in
theorem coprod_baseChange_apply (w : A ⊗[R] (C0 × (Fin (rank d) → R))) :
    ((d.coprod (lift d)).baseChange A) w
      = (d.baseChange A) ((TensorProduct.prodRight R A A C0 (Fin (rank d) → R)) w).1
        + ((lift d).baseChange A) ((TensorProduct.prodRight R A A C0 (Fin (rank d) → R)) w).2 := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, Prod.fst_zero, Prod.snd_zero, add_zero]
  | tmul a x => simp [TensorProduct.prodRight_tmul, LinearMap.coprod_apply, TensorProduct.tmul_add]
  | add x y hx hy => simp only [map_add, hx, hy, Prod.fst_add, Prod.snd_add]; abel

open FermatProofs.S_TwoChartCech_exists_twoTermComplex_kerMapBaseChange_bijective.TwoChartCech.Truncation (comm iota0 prodRight_subtype_baseChange subtype_baseChange_injective)
theorem kerMap_injective [IsNoetherianRing R] [IsLocalRing R] [Module.Flat R C0]
    [Module.Finite R (LinearMap.ker d)] :
    Function.Injective (kerMapBaseChange (model d).d d (iota0 d) (-(lift d)) (S_TwoChartCech_exists_twoTermComplex_kerMapBaseChange_bijective.TwoChartCech.Truncation.comm d) A) := by
  rintro ⟨z, hz⟩ ⟨z', hz'⟩ hzz'
  apply Subtype.ext
  apply subtype_baseChange_injective d A
  apply (TensorProduct.prodRight R A A C0 (Fin (rank d) → R)).injective
  rw [prodRight_subtype_baseChange d A z, prodRight_subtype_baseChange d A z']
  have h1 : ((dK d).baseChange A) z = 0 := hz
  have h2 : ((dK d).baseChange A) z' = 0 := hz'
  rw [h1, h2]
  exact congrArg (·, (0 : A ⊗[R] (Fin (rank d) → R))) (congrArg Subtype.val hzz')

open FermatProofs.S_TwoChartCech_exists_twoTermComplex_kerMapBaseChange_bijective.TwoChartCech.Truncation (mem_range_subtype_baseChange prodRight_apply_eq_baseChange)
theorem kerMap_surjective [IsNoetherianRing R] [IsLocalRing R] [Module.Flat R C0]
    [Module.Finite R (LinearMap.ker d)] :
    Function.Surjective (kerMapBaseChange (model d).d d (iota0 d) (-(lift d)) (S_TwoChartCech_exists_twoTermComplex_kerMapBaseChange_bijective.TwoChartCech.Truncation.comm d) A) := by
  rintro ⟨w, hw⟩
  set w' : A ⊗[R] (C0 × (Fin (rank d) → R)) :=
    ((LinearMap.inl R C0 (Fin (rank d) → R)).baseChange A) w with hw'def
  have hker : ((d.coprod (lift d)).baseChange A) w' = 0 := by
    rw [hw'def, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, LinearMap.coprod_inl]
    exact hw
  obtain ⟨z, hz⟩ := (mem_range_subtype_baseChange d A w').mp hker
  have hpr : (TensorProduct.prodRight R A A C0 (Fin (rank d) → R)) w' = (w, 0) := by
    rw [prodRight_apply_eq_baseChange, hw'def, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
      LinearMap.fst_comp_inl R C0 (Fin (rank d) → R),
      LinearMap.snd_comp_inl R C0 (Fin (rank d) → R),
      LinearMap.baseChange_id, LinearMap.baseChange_zero, LinearMap.id_apply,
      LinearMap.zero_apply]
  have hpair : (((iota0 d).baseChange A) z, ((dK d).baseChange A) z) = (w, 0) := by
    rw [← prodRight_subtype_baseChange d A z, hz, hpr]
  refine ⟨⟨z, (Prod.ext_iff.mp hpair).2⟩, ?_⟩
  exact Subtype.ext (Prod.ext_iff.mp hpair).1

open FermatProofs.S_TwoChartCech_exists_twoTermComplex_kerMapBaseChange_bijective.TwoChartCech.Truncation (surjective_coprod)
theorem cokerMap_surjective [IsNoetherianRing R] [IsLocalRing R] [Module.Flat R C0]
    [Module.Finite R (LinearMap.ker d)] :
    Function.Surjective (cokerMapBaseChange (model d).d d (iota0 d) (-(lift d)) (S_TwoChartCech_exists_twoTermComplex_kerMapBaseChange_bijective.TwoChartCech.Truncation.comm d) A) := by
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ y =>

    have hsurj : Function.Surjective ((d.coprod (lift d)).baseChange A) := by
      rw [LinearMap.baseChange_eq_ltensor]
      exact LinearMap.lTensor_surjective A (surjective_coprod d)
    obtain ⟨w, rfl⟩ := hsurj y
    refine ⟨Submodule.Quotient.mk (-((TensorProduct.prodRight R A A C0 (Fin (rank d) → R)) w).2), ?_⟩
    show Submodule.Quotient.mk (((-(lift d)).baseChange A) _) = _
    rw [LinearMap.baseChange_neg, LinearMap.neg_apply, map_neg, neg_neg, coprod_baseChange_apply,
      Submodule.Quotient.eq]
    refine ⟨-((TensorProduct.prodRight R A A C0 (Fin (rank d) → R)) w).1, ?_⟩
    rw [map_neg]; abel

theorem cokerMap_injective [IsNoetherianRing R] [IsLocalRing R] [Module.Flat R C0]
    [Module.Finite R (LinearMap.ker d)] :
    Function.Injective (cokerMapBaseChange (model d).d d (iota0 d) (-(lift d)) (S_TwoChartCech_exists_twoTermComplex_kerMapBaseChange_bijective.TwoChartCech.Truncation.comm d) A) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  induction q using Submodule.Quotient.induction_on with
  | _ v =>
    have hq' : ((-(lift d)).baseChange A) v ∈ LinearMap.range (d.baseChange A) := by
      rw [← Submodule.Quotient.mk_eq_zero]; exact hq
    obtain ⟨x, hx⟩ := hq'
    rw [LinearMap.baseChange_neg, LinearMap.neg_apply] at hx

    set w := (TensorProduct.prodRight R A A C0 (Fin (rank d) → R)).symm (x, v) with hwdef
    have hw : ((d.coprod (lift d)).baseChange A) w = 0 := by
      rw [coprod_baseChange_apply, hwdef, LinearEquiv.apply_symm_apply, hx, neg_add_cancel]
    obtain ⟨z, hz⟩ := (mem_range_subtype_baseChange d A w).mp hw
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨z, ?_⟩
    show ((dK d).baseChange A) z = v
    have := congrArg Prod.snd (prodRight_subtype_baseChange d A z)
    rw [hz, hwdef, LinearEquiv.apply_symm_apply] at this
    exact this.symm

end BaseChange

open FermatProofs.S_TwoChartCech_exists_twoTermComplex_kerMapBaseChange_bijective.TwoChartCech.Truncation (comm iota0 lift)
def grothendieckComplex [IsNoetherianRing R] [IsLocalRing R] [Module.Flat R C0] [Module.Flat R C1]
    [Module.Finite R (LinearMap.ker d)] : GrothendieckComplex d where
  G := model d
  ι0 := iota0 d
  ι1 := -(lift d)
  comm := S_TwoChartCech_exists_twoTermComplex_kerMapBaseChange_bijective.TwoChartCech.Truncation.comm d
  bijective_kerMap A _ _ := ⟨kerMap_injective d A, kerMap_surjective d A⟩
  bijective_cokerMap A _ _ := ⟨cokerMap_injective d A, cokerMap_surjective d A⟩

end Truncation
p2m_reactivate "FermatProofs.S_TwoChartCech_GrothendieckComplex_nonempty_of_isLocalRing.TwoChartCech.Truncation"

namespace GrothendieckComplex p2m_export "TwoChartCech.GrothendieckComplex" "G bijective_cokerMap ι0 mk comm bijective_kerMap ι1" end GrothendieckComplex
p2m_open_scoped "TwoChartCech.GrothendieckComplex" in

theorem _root_.TwoChartCech.GrothendieckComplex.nonempty_of_isLocalRing {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    [Module.Flat R C0] [Module.Flat R C1] (d : C0 →ₗ[R] C1)
    [Module.Finite R (LinearMap.ker d)] [Module.Finite R (C1 ⧸ LinearMap.range d)] :
    Nonempty (GrothendieckComplex d) :=
  ⟨Truncation.grothendieckComplex d⟩

end TwoChartCech
p2m_reactivate "FermatProofs.S_TwoChartCech_GrothendieckComplex_nonempty_of_isLocalRing.TwoChartCech.Truncation FermatProofs.S_TwoChartCech_GrothendieckComplex_nonempty_of_isLocalRing.TwoChartCech"

end
p2m_reactivate "FermatProofs.S_TwoChartCech_GrothendieckComplex_nonempty_of_isLocalRing.TwoChartCech.Truncation FermatProofs.S_TwoChartCech_GrothendieckComplex_nonempty_of_isLocalRing.TwoChartCech"
end S_TwoChartCech_GrothendieckComplex_nonempty_of_isLocalRing
end FermatProofs
namespace FermatProofs.S_CoherentBaseChange_TwoTermComplex_natCast_finrank_ker_baseChange_sub_natCast_finrank_quotient_range_eq_chi


universe u v w

open scoped TensorProduct
p2m_open "CoherentBaseChange FermatProofs.S_CoherentBaseChange_TwoTermComplex_natCast_finrank_ker_baseChange_sub_natCast_finrank_quotient_range_eq_chi.CoherentBaseChange"

namespace CoherentBaseChange
p2m_export "CoherentBaseChange" "TwoTermComplex"
namespace TwoTermComplex
p2m_export "CoherentBaseChange.TwoTermComplex" "chi C0 d C1"
namespace ChiFieldAux
p2m_open "CoherentBaseChange.TwoTermComplex CoherentBaseChange"

variable {R : Type u} [CommRing R] (G : CoherentBaseChange.TwoTermComplex.{u, v} R)
  (K : Type w) [Field K] [Algebra R K]

noncomputable def rk : ℕ := Module.finrank K (LinearMap.range (G.d.baseChange K))

theorem h0_add_rk :
    Module.finrank K (LinearMap.ker (G.d.baseChange K)) + rk G K =
      Module.finrank K (K ⊗[R] G.C0) := by
  have h := LinearMap.finrank_range_add_finrank_ker (G.d.baseChange K)
  unfold rk; omega

theorem rk_add_h1 :
    rk G K + Module.finrank K ((K ⊗[R] G.C1) ⧸ LinearMap.range (G.d.baseChange K)) =
      Module.finrank K (K ⊗[R] G.C1) := by
  have h := Submodule.finrank_quotient_add_finrank (LinearMap.range (G.d.baseChange K))
  unfold rk; omega

theorem _root_.CoherentBaseChange.TwoTermComplex.natCast_finrank_ker_baseChange_sub_natCast_finrank_quotient_range_eq_chi :
    (Module.finrank K (LinearMap.ker (G.d.baseChange K)) : ℤ) -
      Module.finrank K ((K ⊗[R] G.C1) ⧸ LinearMap.range (G.d.baseChange K)) = G.chi := by
  have : Nontrivial R := (algebraMap R K).domain_nontrivial
  have h0 := h0_add_rk G K
  have h1 := rk_add_h1 G K
  rw [Module.finrank_baseChange] at h0 h1
  show _ = (Module.finrank R G.C0 : ℤ) - (Module.finrank R G.C1 : ℤ)
  have h0' : (Module.finrank K (LinearMap.ker (G.d.baseChange K)) : ℤ) + (rk G K : ℤ) =
      (Module.finrank R G.C0 : ℤ) := by exact_mod_cast h0
  have h1' : (rk G K : ℤ) + (Module.finrank K ((K ⊗[R] G.C1) ⧸
      LinearMap.range (G.d.baseChange K)) : ℤ) = (Module.finrank R G.C1 : ℤ) := by exact_mod_cast h1
  omega

end CoherentBaseChange.TwoTermComplex.ChiFieldAux

end S_CoherentBaseChange_TwoTermComplex_natCast_finrank_ker_baseChange_sub_natCast_finrank_quotient_range_eq_chi
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_SmoothProperCurve_exists_genus_forall_geometricFibre_riemannRoch_imp_eq_of_twoAffineOpenCover


universe u

open scoped TensorProduct
p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve NeronModelInfra AlgebraicCurve~cechDiff"

theorem solution
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c] (𝒱 : C.TwoAffineOpenCover) :
    ∃ g : ℕ, ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
      (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g := by
  classical

  have : Module.Flat R (𝒱.cover c).A0 :=
    Scheme.TwoAffineOpenCover.flat_sections_of_flat c 𝒱.U0 𝒱.isAffineOpen_U0
  have : Module.Flat R (𝒱.cover c).A1 :=
    Scheme.TwoAffineOpenCover.flat_sections_of_flat c 𝒱.U1 𝒱.isAffineOpen_U1
  have : Module.Flat R (𝒱.cover c).A01 :=
    Scheme.TwoAffineOpenCover.flat_sections_of_flat c (𝒱.U0 ⊓ 𝒱.U1) 𝒱.isAffineOpen_inf
  have : Module.Flat R ((𝒱.structureSheafSections c).M0 × (𝒱.structureSheafSections c).M1) :=
    Module.Flat.prod_of_flat _ _
  have : Module.Flat R (𝒱.structureSheafSections c).M01 := inferInstance
  obtain ⟨hfin0, hfin1⟩ := Scheme.TwoAffineOpenCover.finite_H0_H1_structureSheaf 𝒱 c
  have := hfin0
  have := hfin1
  obtain ⟨Γ⟩ := TwoChartCech.GrothendieckComplex.nonempty_of_isLocalRing
    (𝒱.structureSheafSections c).cechDiff
  refine ⟨(1 - Γ.G.chi).toNat, ?_⟩
  intro k _ _ s L _ _ M e he Kc g' hRR

  obtain ⟨f, rfl⟩ : ∃ f : CommRingCat.of R ⟶ CommRingCat.of k, Spec.map f = s :=
    ⟨Spec.preimage s, Spec.map_preimage s⟩
  let : Algebra R k := f.hom.toAlgebra

  have h1 : g' = functionFieldGenus k L := CurveModel.eq_functionFieldGenus_of_forall_ell_sub_ell_eq M hRR

  have h2 : functionFieldGenus k L = (by
      letI := (baseToFunctionField
        (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R k))).toAlgebra
      exact functionFieldGenus k (pullback c (Scheme.TwoAffineOpenCover.specMap R k)).functionField) := by
    let := M.functionFieldAlgebra
    let := (baseToFunctionField
      (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R k))).toAlgebra
    obtain ⟨φ⟩ := nonempty_algEquiv_functionField_of_iso M.toBase
      (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R k)) e he
    exact (functionFieldGenus_eq_of_algEquiv M.functionFieldAlgEquiv).trans (functionFieldGenus_eq_of_algEquiv φ)

  obtain ⟨-, hk0, hk1⟩ :=
    Scheme.TwoAffineOpenCover.finrank_cechDiff_baseChange_of_isAlgClosed 𝒱 c k

  have e0 := LinearEquiv.ofBijective _ (Γ.bijective_kerMap k)
  have e1 := LinearEquiv.ofBijective _ (Γ.bijective_cokerMap k)
  have hchi := CoherentBaseChange.TwoTermComplex.natCast_finrank_ker_baseChange_sub_natCast_finrank_quotient_range_eq_chi Γ.G k
  rw [e0.finrank_eq, e1.finrank_eq, hk0, hk1] at hchi

  rw [h1, h2]
  omega
end S_AlgebraicGeometry_SmoothProperCurve_exists_genus_forall_geometricFibre_riemannRoch_imp_eq_of_twoAffineOpenCover
end FermatProofs

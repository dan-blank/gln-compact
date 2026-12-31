import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.PlacesOverDVR
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Residues.TateResidueTraceCompatibility
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Residues.TateResidueAgreement
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Residues.TateResidueChainRule
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Differentials.CanonicalDivisor
section
attribute [-ext] IsDedekindDomain.HeightOneSpectrum.adicCompletion.ext
namespace FermatProofs.S_AlgebraicCurve_tateCommFinite

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 6400000
set_option maxHeartbeats 12800000

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor Pic0 HasCanonicalLocalResidueKStar algebraMap_mem_adicCompletionIntegers_iff"
p2m_open "AlgebraicCurve"
end AlgebraicCurve
namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor Pic0 HasCanonicalLocalResidueKStar algebraMap_mem_adicCompletionIntegers_iff"
namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue heightOneSpectrum heightOneSpectrum_asIdeal ord ord_unit_smul_zpow exists_unit_mul_zpow FiniteResidue.finite algebraMap_mem' toValuationSubring mk restrict adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place AlgebraicCurve"
end AlgebraicCurve.Place
namespace Filter
p2m_export "Filter" "mem_bot ker mk mem_comap mem_ker comap unique map"
p2m_open "Filter"
end Filter
namespace IsDedekindDomain
p2m_export "IsDedekindDomain" "HeightOneSpectrum.ext mk HeightOneSpectrum"
p2m_open "IsDedekindDomain"
end IsDedekindDomain
namespace IsDedekindDomain
p2m_export "IsDedekindDomain" "HeightOneSpectrum.ext mk HeightOneSpectrum"
namespace HeightOneSpectrum
p2m_export "IsDedekindDomain.HeightOneSpectrum" "valuation_of_algebraMap intValuation_le_pow_iff_mem isMaximal mk comap valuedAdicCompletion_eq_valuation' adicCompletion valuation adicCompletionIntegers valuedAdicCompletion_surjective mem_integers_of_valuation_le_one denseRange_algebraMap intValuation completionIdeal adicCompletion.mem_completionIdeal_pow"
p2m_open "IsDedekindDomain.HeightOneSpectrum IsDedekindDomain"
end IsDedekindDomain.HeightOneSpectrum
namespace IsLocalRing
p2m_export "IsLocalRing" "ResidueField maximalIdeal maximalIdeal.isMaximal of_injective"
p2m_open "IsLocalRing"
end IsLocalRing
namespace LinearMap
p2m_export "LinearMap" "mulLeft_apply mem_range range sub_apply ker_eq_bot id range_comp mulLeft ker_comp mk id_apply ext comp quotKerEquivRange restrictScalars ker mem_ker comp_apply mem_range_self restrict"
p2m_open "LinearMap"
end LinearMap
namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite"
namespace PlaceCompletionComparison
p2m_open "ModularCurve"
end ModularCurve.PlaceCompletionComparison
namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "tateCommRestrict_apply tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft TateCommutatorFinite"
p2m_open "ModularCurve.TateResidue ModularCurve"
end ModularCurve.TateResidue
namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite"
namespace PlaceCompletion₃
p2m_open "ModularCurve"
end ModularCurve.PlaceCompletion₃
namespace MonoidWithZeroHom
p2m_export "MonoidWithZeroHom" "id_apply id ext mk coe_one comp_apply comp"
p2m_open "MonoidWithZeroHom"
end MonoidWithZeroHom
namespace Multiplicative
p2m_export "Multiplicative" "ext"
p2m_open "Multiplicative"
end Multiplicative
namespace NumberField
p2m_export "NumberField" "mk"
p2m_open "NumberField"
end NumberField
namespace Pointwise
p2m_open "Pointwise"
end Pointwise
namespace Submodule
p2m_export "Submodule" "quotEquivOfEq inclusion mem_sup_right smul_mem' mk mem_bot coe_mem Quotient.mk span restrictScalars projectionOnto_apply_left restrictScalars_top mem_closure_iff comapSubtypeEquivOfLe Quotient.restrictScalarsEquiv mem_comap Quotient.equiv mem_span_singleton mkQ map_smul' zero quotientQuotientEquivQuotient Quotient.mk_surjective restrictScalars_mono map mem_inf inclusion_apply Quotient.mk_eq_zero exists_isCompl projectionOnto finiteDimensional_of_le smul_def mk_eq_zero restrictScalarsEquiv mkQ_apply ext subtype_apply ker_mkQ comap finiteDimensional_sup mem_sup_left restrictScalars_mem"
p2m_open "Submodule"
end Submodule
namespace Topology
p2m_open "Topology"
end Topology
namespace WithZero
p2m_export "WithZero" "coe_one map coe_mul exp_eq_coe_ofAdd exp_ne_zero exp exp_zero exp_le_exp"
p2m_open "WithZero"
end WithZero

section
namespace IsLocalRing p2m_export "IsLocalRing" "ResidueField maximalIdeal maximalIdeal.isMaximal of_injective" end IsLocalRing
end

section
section

set_option maxHeartbeats 6400000
set_option linter.unusedSectionVars false

p2m_open "LinearMap FermatProofs.S_AlgebraicCurve_tateCommFinite.LinearMap Submodule FermatProofs.S_AlgebraicCurve_tateCommFinite.Submodule"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "tateCommRestrict_apply tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft TateCommutatorFinite"
p2m_open "ModularCurve.TateResidue ModularCurve"

end ModularCurve.TateResidue

end

end

end

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_tateCommFinite.WithZero IsLocalRing FermatProofs.S_AlgebraicCurve_tateCommFinite.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor Pic0 HasCanonicalLocalResidueKStar algebraMap_mem_adicCompletionIntegers_iff"
p2m_open "AlgebraicCurve"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue heightOneSpectrum heightOneSpectrum_asIdeal ord ord_unit_smul_zpow exists_unit_mul_zpow FiniteResidue.finite algebraMap_mem' toValuationSubring mk restrict adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place"

variable {K F}

variable (v : Place K F)

end Place

namespace Divisor
p2m_export "AlgebraicCurve.Divisor" "smul_def"
p2m_open "AlgebraicCurve.Divisor"

variable {K F}

end Divisor

namespace Pic0
p2m_export "AlgebraicCurve.Pic0" "mk mk_surjective"
p2m_open "AlgebraicCurve.Pic0"

variable {K F}

end Pic0

namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue heightOneSpectrum heightOneSpectrum_asIdeal ord ord_unit_smul_zpow exists_unit_mul_zpow FiniteResidue.finite algebraMap_mem' toValuationSubring mk restrict adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place"

p2m_open_scoped "Pointwise FermatProofs.S_AlgebraicCurve_tateCommFinite.Pointwise"

variable {K F}
variable (σ : F ≃ₐ[K] F)

variable (v : Place K F)

end Place

namespace Divisor
p2m_export "AlgebraicCurve.Divisor" "smul_def"
p2m_open "AlgebraicCurve.Divisor"

p2m_open_scoped "Pointwise FermatProofs.S_AlgebraicCurve_tateCommFinite.Pointwise"

variable {K F}

end Divisor

namespace Pic0
p2m_export "AlgebraicCurve.Pic0" "mk mk_surjective"
p2m_open "AlgebraicCurve.Pic0"

p2m_open_scoped "Pointwise FermatProofs.S_AlgebraicCurve_tateCommFinite.Pointwise"

variable {K F}

end Pic0

namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue heightOneSpectrum heightOneSpectrum_asIdeal ord ord_unit_smul_zpow exists_unit_mul_zpow FiniteResidue.finite algebraMap_mem' toValuationSubring mk restrict adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place"

variable {K F}
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]

end Place

end AlgebraicCurve

end
end

end

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_tateCommFinite.WithZero IsLocalRing FermatProofs.S_AlgebraicCurve_tateCommFinite.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor Pic0 HasCanonicalLocalResidueKStar algebraMap_mem_adicCompletionIntegers_iff"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue heightOneSpectrum heightOneSpectrum_asIdeal ord ord_unit_smul_zpow exists_unit_mul_zpow FiniteResidue.finite algebraMap_mem' toValuationSubring mk restrict adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place"

section SinglePlace

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

theorem ord_nonneg_of_mem {f : F} (hf : f ∈ v.toValuationSubring) : 0 ≤ v.ord f :=
  _root_.AlgebraicCurve.Place.ord_nonneg_of_mem₂ v hf

theorem mem_of_ord_nonneg {f : F} (hf : f ≠ 0) (h : 0 ≤ v.ord f) :
    f ∈ v.toValuationSubring := _root_.AlgebraicCurve.Place.mem_of_ord_nonneg₂ v hf h

end SinglePlace

end Place

end AlgebraicCurve

end
end

end

section
section

section

variable {F : Type*} [Field F]

namespace ValuationSubring p2m_export "ValuationSubring" "comap subtype mem_comap subtype_apply algebraMap_apply ext zero_mem mk mul_mem add_mem valuation inclusion" end ValuationSubring
p2m_open_scoped "ValuationSubring" in
theorem ValuationSubring.valued_eq_one_of_isUnit {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] [hv : Valued K Γ₀] (x : hv.v.valuationSubring)
    (hx : IsUnit x) : Valued.v x.val = 1 := by
  obtain ⟨u, hu⟩ := hx
  apply le_antisymm ((hv.v.mem_valuationSubring_iff _).1 x.2)
  rw [← Valued.v.map_one (R := K), ← Submonoid.coe_one, ← u.mul_inv, hu,
    Submonoid.coe_mul, Valued.v.map_mul]
  nth_rw 2 [← mul_one (Valued.v x.val)]
  exact mul_le_mul_right ((hv.v.mem_valuationSubring_iff _).1 (u⁻¹.val.property)) _

p2m_open_scoped "ValuationSubring" in
theorem ValuationSubring.isUnit_of_valued_eq_one {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] [hv : Valued K Γ₀] (x : hv.v.valuationSubring)
    (hx : Valued.v x.val = 1) : IsUnit x := by
  have : IsUnit x.val := by rw [isUnit_iff_ne_zero, ne_eq, ← map_eq_zero hv.v, hx]; aesop
  obtain ⟨u, hu⟩ := this
  have exists_unit_solvesRepEquation_near_one_le : Valued.v u⁻¹.val ≤ 1 := by
    rw [← one_mul (Valued.v _), ← hx, ← hu, ← Valued.v.map_mul, u.mul_inv, hu, hx, Valued.v.map_one]
  rw [isUnit_iff_exists]
  exact ⟨⟨u⁻¹.val, exists_unit_solvesRepEquation_near_one_le⟩,  ⟨by aesop, by aesop⟩⟩

p2m_open_scoped "ValuationSubring" in
theorem ValuationSubring.isUnit_iff_valued_eq_one {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] [hv : Valued K Γ₀] (x : hv.v.valuationSubring) :
    IsUnit x ↔ Valued.v x.val = 1 :=
  ⟨valued_eq_one_of_isUnit x, isUnit_of_valued_eq_one x⟩

end

end

end

section
section

set_option synthInstance.maxHeartbeats 3200000
set_option maxHeartbeats 6400000

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.S_AlgebraicCurve_tateCommFinite.IsLocalRing WithZero FermatProofs.S_AlgebraicCurve_tateCommFinite.WithZero MonoidWithZeroHom FermatProofs.S_AlgebraicCurve_tateCommFinite.MonoidWithZeroHom"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor Pic0 HasCanonicalLocalResidueKStar algebraMap_mem_adicCompletionIntegers_iff"
namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue heightOneSpectrum heightOneSpectrum_asIdeal ord ord_unit_smul_zpow exists_unit_mul_zpow FiniteResidue.finite algebraMap_mem' toValuationSubring mk restrict adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place AlgebraicCurve"

end AlgebraicCurve.Place

end
end

end

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.AlgebraicCurve AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_tateCommFinite.AlgebraicCurve.Place LinearMap FermatProofs.S_AlgebraicCurve_tateCommFinite.LinearMap Submodule FermatProofs.S_AlgebraicCurve_tateCommFinite.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.TateResidue"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "tateCommRestrict_apply tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft TateCommutatorFinite"
p2m_open "ModularCurve.TateResidue ModularCurve"

end ModularCurve.TateResidue

end

end

end

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.AlgebraicCurve AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_tateCommFinite.AlgebraicCurve.Place LinearMap FermatProofs.S_AlgebraicCurve_tateCommFinite.LinearMap Submodule FermatProofs.S_AlgebraicCurve_tateCommFinite.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.TateResidue"
p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.S_AlgebraicCurve_tateCommFinite.IsLocalRing"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "tateCommRestrict_apply tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft TateCommutatorFinite"
p2m_open "ModularCurve.TateResidue ModularCurve"

section PoleWindow

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

variable (K L) in

def TateResidueClearPole : Prop :=
  ∀ (u : Place K L) (πh : u.adicCompletionIntegers) (_ : Irreducible πh)
    (fh : u.adicCompletion),
    ∃ M : ℕ, (πh : u.adicCompletion)^M * fh ∈ u.adicCompletionIntegers

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (tateResidue_clearPole)
theorem clearPole_discharged : TateResidueClearPole K L :=
  fun u πh hπh fh => tateResidue_clearPole u πh hπh fh

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (mem_poleWindowKSubmod_iff poleWindowKSubmod)
theorem lmul_mem_poleWindow (πh : u.adicCompletionIntegers) (M : ℕ) (fh : u.adicCompletion)
    (hM : (πh : u.adicCompletion)^M * fh ∈ u.adicCompletionIntegers)
    {a : u.adicCompletion} (ha : a ∈ u.adicCompletionIntegers) :
    fh * a ∈ poleWindowKSubmod u πh M := by
  rw [mem_poleWindowKSubmod_iff, ← mul_assoc]; exact mul_mem hM ha

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (tateProj_of_mem)
theorem ker_tateProj_inf_integers :
    LinearMap.ker (tateProj u) ⊓ adicIntegersKSubmod u = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨hker, hint⟩ := Submodule.mem_inf.mp hx
  have h0 : tateProj u x = 0 := LinearMap.mem_ker.mp hker
  rw [Submodule.mem_bot, ← tateProj_of_mem u hint, h0]

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (TateBoundedPoleQuotientFinite)
theorem finiteDimensional_ker_inf_poleWindow [u.FiniteResidue]
    (hPW : TateBoundedPoleQuotientFinite K L)
    (πh : u.adicCompletionIntegers) (hπh : Irreducible πh) (M : ℕ) :
    FiniteDimensional K
      ((LinearMap.ker (tateProj u) ⊓ poleWindowKSubmod u πh M : Submodule K _)) := by
  have := hPW u πh hπh M
  set A := adicIntegersKSubmod u
  set P := poleWindowKSubmod u πh M
  let A' : Submodule K P := A.comap P.subtype
  let ι : (LinearMap.ker (tateProj u) ⊓ P : Submodule K _) →ₗ[K] P ⧸ A' :=
    (A'.mkQ).comp (Submodule.inclusion inf_le_right)
  refine FiniteDimensional.of_injective ι ?_
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro xh hxker
  obtain ⟨x, hxkp⟩ := xh
  obtain ⟨hxk, hxp⟩ := Submodule.mem_inf.mp hxkp
  simp only [ι, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.inclusion_apply] at hxker
  have hxA : x ∈ A := hxker
  have hx0 : x = 0 := by
    have hbot : x ∈ (⊥ : Submodule K u.adicCompletion) := by
      rw [← ker_tateProj_inf_integers u]; exact Submodule.mem_inf.mpr ⟨hxk, hxA⟩
    exact (Submodule.mem_bot K).mp hbot
  exact Subtype.ext hx0

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (adicIntegersKSubmod_le_poleWindowKSubmod tateProj_mem_integers)
theorem finiteDimensional_principalPart_range [u.FiniteResidue]
    (hCP : TateResidueClearPole K L) (hPW : TateBoundedPoleQuotientFinite K L)
    (fh : u.adicCompletion) :
    FiniteDimensional K
      (LinearMap.range
        ((LinearMap.id - tateProj u) ∘ₗ completionMulLeft u fh ∘ₗ (adicIntegersKSubmod u).subtype)) := by
  obtain ⟨πh, hπh⟩ := IsDiscreteValuationRing.exists_irreducible u.adicCompletionIntegers
  obtain ⟨M, hM⟩ := hCP u πh hπh fh
  have := finiteDimensional_ker_inf_poleWindow u hPW πh hπh M
  refine Submodule.finiteDimensional_of_le
    (S₂ := LinearMap.ker (tateProj u) ⊓ poleWindowKSubmod u πh M) ?_
  rintro y ⟨⟨a, ha⟩, rfl⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sub_apply,
    LinearMap.id_apply]
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · rw [LinearMap.mem_ker, map_sub, tateProj_of_mem u (tateProj_mem_integers u _), sub_self]
  · exact sub_mem (lmul_mem_poleWindow u πh M fh hM ha)
      (adicIntegersKSubmod_le_poleWindowKSubmod u πh M (tateProj_mem_integers u _))

theorem tateComm_target_le_range (pA φ ψ : u.adicCompletion →ₗ[K] u.adicCompletion)
    (Rf Rg : Submodule K u.adicCompletion) :
    Submodule.map (pA ∘ₗ ψ) Rf ⊔ Submodule.map (pA ∘ₗ φ) Rg ≤ LinearMap.range pA := by
  refine sup_le ?_ ?_ <;>
  · rintro y ⟨x, _, rfl⟩; exact LinearMap.mem_range_self pA _

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (range_tateProj)
theorem commFinite_of_clearPole_of_poleWindowFinite
    [∀ u : Place K L, u.FiniteResidue]
    (hCP : TateResidueClearPole K L) (hPW : TateBoundedPoleQuotientFinite K L) :
    TateCommutatorFinite K L := by
  intro u fh gh
  have hcomm : completionMulLeft u fh ∘ₗ completionMulLeft u gh = completionMulLeft u gh ∘ₗ completionMulLeft u fh := by
    ext x
    show fh * (gh * x) = gh * (fh * x)
    ring
  have hRf := finiteDimensional_principalPart_range u hCP hPW fh
  have hRg := finiteDimensional_principalPart_range u hCP hPW gh
  set pA := tateProj u
  set A := adicIntegersKSubmod u
  set Rf := LinearMap.range ((LinearMap.id - pA) ∘ₗ completionMulLeft u fh ∘ₗ A.subtype)
  set Rg := LinearMap.range ((LinearMap.id - pA) ∘ₗ completionMulLeft u gh ∘ₗ A.subtype)
  set S : Submodule K u.adicCompletion :=
    Submodule.map (pA ∘ₗ completionMulLeft u gh) Rf ⊔ Submodule.map (pA ∘ₗ completionMulLeft u fh) Rg

  have : FiniteDimensional K (Submodule.map (pA ∘ₗ completionMulLeft u gh) Rf) := Module.Finite.map _ _
  have : FiniteDimensional K (Submodule.map (pA ∘ₗ completionMulLeft u fh) Rg) := Module.Finite.map _ _
  have hSfin : FiniteDimensional K S := Submodule.finiteDimensional_sup _ _

  have hSle : S ≤ LinearMap.range pA :=
    tateComm_target_le_range u pA (completionMulLeft u fh) (completionMulLeft u gh) Rf Rg
  have : FiniteDimensional K (S.comap (LinearMap.range pA).subtype) := by
    have e := Submodule.comapSubtypeEquivOfLe hSle
    exact FiniteDimensional.of_injective e.toLinearMap e.injective

  refine Submodule.finiteDimensional_of_le (S₂ := S.comap (LinearMap.range pA).subtype) ?_
  rintro y ⟨⟨a, haR⟩, rfl⟩
  have haA : a ∈ adicIntegersKSubmod u := range_tateProj u ▸ haR
  rw [Submodule.mem_comap, Submodule.subtype_apply, tateCommRestrict_apply,
    tateComm_eq_of_commute hcomm a]
  refine sub_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · exact ⟨(completionMulLeft u fh) a - pA ((completionMulLeft u fh) a), ⟨⟨a, haA⟩, rfl⟩, rfl⟩
  · exact ⟨(completionMulLeft u gh) a - pA ((completionMulLeft u gh) a), ⟨⟨a, haA⟩, rfl⟩, rfl⟩

theorem commFinite_of_poleWindowFinite [∀ u : Place K L, u.FiniteResidue]
    (hPW : TateBoundedPoleQuotientFinite K L) :
    TateCommutatorFinite K L :=
  commFinite_of_clearPole_of_poleWindowFinite
    clearPole_discharged hPW

end PoleWindow

end ModularCurve.TateResidue

end

end

end

section
section

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 1600000

p2m_open_scoped "WithZero FermatProofs.S_AlgebraicCurve_tateCommFinite.WithZero Multiplicative FermatProofs.S_AlgebraicCurve_tateCommFinite.Multiplicative Topology FermatProofs.S_AlgebraicCurve_tateCommFinite.Topology"
p2m_open "Filter FermatProofs.S_AlgebraicCurve_tateCommFinite.Filter"

namespace IsDedekindDomain
p2m_export "IsDedekindDomain" "HeightOneSpectrum.ext mk HeightOneSpectrum"
namespace HeightOneSpectrum
p2m_export "IsDedekindDomain.HeightOneSpectrum" "valuation_of_algebraMap intValuation_le_pow_iff_mem isMaximal mk comap valuedAdicCompletion_eq_valuation' adicCompletion valuation adicCompletionIntegers valuedAdicCompletion_surjective mem_integers_of_valuation_le_one denseRange_algebraMap intValuation completionIdeal adicCompletion.mem_completionIdeal_pow"
p2m_open "IsDedekindDomain.HeightOneSpectrum IsDedekindDomain"

variable {A : Type*} (K : Type*) [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    [IsDedekindDomain A] (v : HeightOneSpectrum A)

namespace adicCompletion
p2m_export "IsDedekindDomain.HeightOneSpectrum.adicCompletion" "mem_completionIdeal_pow"
p2m_open "IsDedekindDomain.HeightOneSpectrum.adicCompletion"

local notation "vK" => (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)

end adicCompletion

end IsDedekindDomain.HeightOneSpectrum

end

end

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.S_AlgebraicCurve_tateCommFinite.IsLocalRing WithZero FermatProofs.S_AlgebraicCurve_tateCommFinite.WithZero"
p2m_open "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletion₃ AlgebraicCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.AlgebraicCurve AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_tateCommFinite.AlgebraicCurve.Place"

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite"
namespace PlaceCompletionComparison
p2m_open "ModularCurve"

attribute [local instance] FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.PlaceCompletionComparison.placeCompletionComparison_subsingletonHeightOneSpectrumDVR

section Bridge

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (w : Place K F)

local notation "O_w" => w.toValuationSubring
local notation "𝔪_w" => IsLocalRing.maximalIdeal w.toValuationSubring
local notation "O_W" => w.adicCompletionIntegers
local notation "𝔪_W" => w.heightOneSpectrum.completionIdeal F

end Bridge

end ModularCurve.PlaceCompletionComparison
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.AlgebraicCurve AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_tateCommFinite.AlgebraicCurve.Place LinearMap FermatProofs.S_AlgebraicCurve_tateCommFinite.LinearMap Submodule FermatProofs.S_AlgebraicCurve_tateCommFinite.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.TateResidue FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"
p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.S_AlgebraicCurve_tateCommFinite.IsLocalRing"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "tateCommRestrict_apply tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft TateCommutatorFinite"
p2m_open "ModularCurve.TateResidue ModularCurve"

section PoleWindowShift

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (DVRQuotientPowFinite poleWindowFinite_of_DVRQuotPowKFinite)
theorem commFinite_of_DVRQuotPowKFinite [∀ u : Place K L, u.FiniteResidue]
    (hDVR : DVRQuotientPowFinite K L) :
    TateCommutatorFinite K L :=
  commFinite_of_poleWindowFinite
    (poleWindowFinite_of_DVRQuotPowKFinite hDVR)

end PoleWindowShift
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

end ModularCurve.TateResidue
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.AlgebraicCurve AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_tateCommFinite.AlgebraicCurve.Place LinearMap FermatProofs.S_AlgebraicCurve_tateCommFinite.LinearMap Submodule FermatProofs.S_AlgebraicCurve_tateCommFinite.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.TateResidue"
p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.S_AlgebraicCurve_tateCommFinite.IsLocalRing"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "tateCommRestrict_apply tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft TateCommutatorFinite"
p2m_open "ModularCurve.TateResidue ModularCurve"

section DVRQuotDischarge

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (DVRCotangentFinite DVRQuotPowKFinite_of_cotangent)
theorem commFinite_of_cotangent [∀ u : Place K L, u.FiniteResidue]
    (hCot : DVRCotangentFinite K L) :
    TateCommutatorFinite K L :=
  commFinite_of_DVRQuotPowKFinite
    (DVRQuotPowKFinite_of_cotangent hCot)

end DVRQuotDischarge
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

end ModularCurve.TateResidue
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.AlgebraicCurve AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_tateCommFinite.AlgebraicCurve.Place LinearMap FermatProofs.S_AlgebraicCurve_tateCommFinite.LinearMap Submodule FermatProofs.S_AlgebraicCurve_tateCommFinite.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.TateResidue FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"
p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.S_AlgebraicCurve_tateCommFinite.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.S_AlgebraicCurve_tateCommFinite.IsLocalRing"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "tateCommRestrict_apply tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft TateCommutatorFinite"
p2m_open "ModularCurve.TateResidue ModularCurve"

section DVRCotangentDischarge

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

attribute [local instance] FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue.instIsScalarTower_K_toValuationSubring_adicCompletionIntegers

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (tateResidue_DVRCotangentKFinite)
theorem _root_.AlgebraicCurve.tateCommFinite [∀ u : Place K L, u.FiniteResidue] :
    TateCommutatorFinite K L :=
  commFinite_of_cotangent tateResidue_DVRCotangentKFinite

end DVRCotangentDischarge
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

end ModularCurve.TateResidue
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.TateResidue"
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.PlaceCompletionComparison FermatProofs.S_AlgebraicCurve_tateCommFinite.ModularCurve.TateResidue"

end S_AlgebraicCurve_tateCommFinite
end FermatProofs
end
section
namespace FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute
attribute [-instance] AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal

set_option autoImplicit false

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 6400000
set_option maxHeartbeats 12800000

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
p2m_open "AlgebraicCurve"
end AlgebraicCurve
namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
namespace Place
p2m_export "AlgebraicCurve.Place" "ext FiniteResidue ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' toValuationSubring dCoord DCoordGenerates differentialCoeff uniformizer localResidue localResidue_eq_zero_of_ord_nonneg ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place AlgebraicCurve"
end AlgebraicCurve.Place
namespace IntermediateField
p2m_export "IntermediateField" "toAlgebra val isIntegral_iff ext comap mem_top"
p2m_open "IntermediateField"
end IntermediateField
namespace IsDedekindDomain
p2m_export "IsDedekindDomain" "HeightOneSpectrum"
p2m_open "IsDedekindDomain"
end IsDedekindDomain
namespace IsDedekindDomain
p2m_export "IsDedekindDomain" "HeightOneSpectrum"
namespace HeightOneSpectrum
p2m_export "IsDedekindDomain.HeightOneSpectrum" "comap adicCompletion adicCompletionIntegers"
p2m_open "IsDedekindDomain.HeightOneSpectrum IsDedekindDomain"
end IsDedekindDomain.HeightOneSpectrum
namespace IsLocalRing
p2m_open "IsLocalRing"
end IsLocalRing
namespace KaehlerDifferential
p2m_export "KaehlerDifferential" "D"
p2m_open "KaehlerDifferential"
end KaehlerDifferential
namespace LinearMap
p2m_export "LinearMap" "codRestrict inr ext isIntegral"
p2m_open "LinearMap"
end LinearMap
namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite ResidueTraceCompletion.ResidueCommutesWithCompletionTrace"
namespace ResidueTraceCompletion
p2m_export "ModularCurve.ResidueTraceCompletion" "ResidueCommutesWithCompletionTrace"
p2m_open "ModularCurve.ResidueTraceCompletion ModularCurve"
end ModularCurve.ResidueTraceCompletion
namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite ResidueTraceCompletion.ResidueCommutesWithCompletionTrace"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "TateCommutatorFinite TateResidueAgreement TateResidueChainRule TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"
end ModularCurve.TateResidue
namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite ResidueTraceCompletion.ResidueCommutesWithCompletionTrace"
namespace FiberLocalizedPolarApprox
p2m_open "ModularCurve"
end ModularCurve.FiberLocalizedPolarApprox
namespace Module
p2m_open "Module"
end Module
namespace MonoidWithZeroHom
p2m_export "MonoidWithZeroHom" "ext inr"
p2m_open "MonoidWithZeroHom"
end MonoidWithZeroHom
namespace NNReal
p2m_export "NNReal" "coe_eq_zero"
p2m_open "NNReal"
end NNReal
namespace Pointwise
p2m_open "Pointwise"
end Pointwise
namespace Polynomial
p2m_export "Polynomial" "ext_iff toSubring ext ring"
p2m_open "Polynomial"
end Polynomial
namespace Submodule
p2m_export "Submodule" "mem_comap mem_top coe_eq_zero ext comap"
p2m_open "Submodule"
end Submodule
namespace Valuation
p2m_export "Valuation" "ext map_sub IsRankOneDiscrete comap"
namespace IsRankOneDiscrete
p2m_open "Valuation.IsRankOneDiscrete Valuation"
end Valuation.IsRankOneDiscrete
namespace Valued
p2m_export "Valued" "v"
p2m_open "Valued"
end Valued
namespace WithZero
p2m_open "WithZero"
end WithZero
namespace WithZeroMulInt
p2m_open "WithZeroMulInt"
end WithZeroMulInt

section
section

set_option maxHeartbeats 6400000
set_option linter.unusedSectionVars false

p2m_open "LinearMap FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.LinearMap Submodule FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.Submodule"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite ResidueTraceCompletion.ResidueCommutesWithCompletionTrace"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "TateCommutatorFinite TateResidueAgreement TateResidueChainRule TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

end ModularCurve.TateResidue

end

end

end

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.WithZero IsLocalRing FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
p2m_open "AlgebraicCurve"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

namespace Place
p2m_export "AlgebraicCurve.Place" "ext FiniteResidue ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' toValuationSubring dCoord DCoordGenerates differentialCoeff uniformizer localResidue localResidue_eq_zero_of_ord_nonneg ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place"

variable {K F}

variable (v : Place K F)

end Place

namespace Divisor
p2m_open "AlgebraicCurve.Divisor"

variable {K F}

end Divisor

namespace Pic0
p2m_open "AlgebraicCurve.Pic0"

variable {K F}

end Pic0

namespace Place
p2m_export "AlgebraicCurve.Place" "ext FiniteResidue ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' toValuationSubring dCoord DCoordGenerates differentialCoeff uniformizer localResidue localResidue_eq_zero_of_ord_nonneg ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place"

p2m_open_scoped "Pointwise FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.Pointwise"

variable {K F}
variable (σ : F ≃ₐ[K] F)

variable (v : Place K F)

end Place

namespace Divisor
p2m_open "AlgebraicCurve.Divisor"

p2m_open_scoped "Pointwise FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.Pointwise"

variable {K F}

end Divisor

namespace Pic0
p2m_open "AlgebraicCurve.Pic0"

p2m_open_scoped "Pointwise FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.Pointwise"

variable {K F}

end Pic0

namespace Place
p2m_export "AlgebraicCurve.Place" "ext FiniteResidue ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' toValuationSubring dCoord DCoordGenerates differentialCoeff uniformizer localResidue localResidue_eq_zero_of_ord_nonneg ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place"

variable {K F}
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]

end Place

end AlgebraicCurve

end
end

end

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.WithZero IsLocalRing FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ext FiniteResidue ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' toValuationSubring dCoord DCoordGenerates differentialCoeff uniformizer localResidue localResidue_eq_zero_of_ord_nonneg ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place"

section SinglePlace

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

private theorem _root_.AlgebraicCurve.Place.ord_nonneg_of_mem {f : F} (hf : f ∈ v.toValuationSubring) : 0 ≤ v.ord f :=
  _root_.AlgebraicCurve.Place.ord_nonneg_of_mem₂ v hf

p2m_export "AlgebraicCurve.Place" "ord_nonneg_of_mem"
private theorem _root_.AlgebraicCurve.Place.mem_of_ord_nonneg {f : F} (hf : f ≠ 0) (h : 0 ≤ v.ord f) :
    f ∈ v.toValuationSubring := _root_.AlgebraicCurve.Place.mem_of_ord_nonneg₂ v hf h

p2m_export "AlgebraicCurve.Place" "mem_of_ord_nonneg"
private theorem _root_.AlgebraicCurve.Place.mem_iff_ord_nonneg {f : F} (hf : f ≠ 0) :
    f ∈ v.toValuationSubring ↔ 0 ≤ v.ord f :=
  ⟨v.ord_nonneg_of_mem, v.mem_of_ord_nonneg hf⟩

p2m_export "AlgebraicCurve.Place" "mem_iff_ord_nonneg"
theorem exists_ord_pos : ∃ f : F, f ≠ 0 ∧ 0 < v.ord f := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  refine ⟨(π : F), ?_, ?_⟩
  · simpa [ne_eq, ZeroMemClass.coe_eq_zero] using hπ.ne_zero
  · rw [v.ord_coe_irreducible hπ]
    exact one_pos

end SinglePlace

section Restrict

variable {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F'] [Algebra F F']

private theorem algebraMap_ne_zero {f : F} (hf : f ≠ 0) : algebraMap F F' f ≠ 0 := by
  simpa using hf

variable (w : Place K F')

variable [Algebra.IsIntegral F F']

end Restrict

end Place

end AlgebraicCurve

end
end

end

section
section

noncomputable section

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
p2m_open "AlgebraicCurve"

variable {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [Algebra.IsIntegral F F'] [HasPrincipalDivisors K F']

namespace Place
p2m_export "AlgebraicCurve.Place" "ext FiniteResidue ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' toValuationSubring dCoord DCoordGenerates differentialCoeff uniformizer localResidue localResidue_eq_zero_of_ord_nonneg ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place"

end Place

namespace Divisor
p2m_open "AlgebraicCurve.Divisor"

end Divisor

namespace Divisor
p2m_open "AlgebraicCurve.Divisor"

end Divisor

end AlgebraicCurve

end
end

end

section
section

set_option synthInstance.maxHeartbeats 3200000
set_option maxHeartbeats 6400000

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsLocalRing WithZero FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.WithZero MonoidWithZeroHom FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.MonoidWithZeroHom"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
namespace Place
p2m_export "AlgebraicCurve.Place" "ext FiniteResidue ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' toValuationSubring dCoord DCoordGenerates differentialCoeff uniformizer localResidue localResidue_eq_zero_of_ord_nonneg ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place AlgebraicCurve"

end AlgebraicCurve.Place

end
end

end

section
section

set_option synthInstance.maxHeartbeats 3200000
set_option maxHeartbeats 6400000

noncomputable section

p2m_open "Polynomial FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.Polynomial IsLocalRing FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsLocalRing IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsDedekindDomain"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
namespace Place
p2m_export "AlgebraicCurve.Place" "ext FiniteResidue ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' toValuationSubring dCoord DCoordGenerates differentialCoeff uniformizer localResidue localResidue_eq_zero_of_ord_nonneg ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place AlgebraicCurve"

end AlgebraicCurve.Place

end
end

end

section
section

set_option synthInstance.maxHeartbeats 3200000
set_option maxHeartbeats 6400000

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsLocalRing WithZero FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.WithZero"

p2m_open_scoped "Valued FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.Valued WithZero FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.WithZero"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
namespace Place
p2m_export "AlgebraicCurve.Place" "ext FiniteResidue ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' toValuationSubring dCoord DCoordGenerates differentialCoeff uniformizer localResidue localResidue_eq_zero_of_ord_nonneg ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place AlgebraicCurve"

end AlgebraicCurve.Place

end
end

end

section
section

noncomputable section

p2m_open "KaehlerDifferential FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.KaehlerDifferential"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
p2m_open "AlgebraicCurve"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

namespace IsCurveOver
p2m_open "AlgebraicCurve.IsCurveOver"

variable {K F}

end IsCurveOver

namespace Place
p2m_export "AlgebraicCurve.Place" "ext FiniteResidue ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' toValuationSubring dCoord DCoordGenerates differentialCoeff uniformizer localResidue localResidue_eq_zero_of_ord_nonneg ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap adicCompletion adicCompletionIntegers"
p2m_open "AlgebraicCurve.Place"

variable {K F}
variable (v : Place K F)

end Place

variable {K F}

variable (K F)

end AlgebraicCurve

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite ResidueTraceCompletion.ResidueCommutesWithCompletionTrace"
p2m_open "ModularCurve"

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.AlgebraicCurve"

end ModularCurve

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
p2m_open "AlgebraicCurve"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

end AlgebraicCurve

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite ResidueTraceCompletion.ResidueCommutesWithCompletionTrace"
p2m_open "ModularCurve"

end ModularCurve

end
end

end

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.WithZero"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
p2m_open "AlgebraicCurve"

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

variable {D E : Divisor K F}

variable (K F)

end AlgebraicCurve

end

end

end

section
section

set_option linter.unusedSectionVars false

set_option synthInstance.maxHeartbeats 3200000
set_option maxHeartbeats 6400000

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.WithZero Module FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.Module IsLocalRing FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsLocalRing Module.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
p2m_open "AlgebraicCurve"

section ResidueObstruction

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]
variable [HasCanonicalLocalResidueKStar K E] [HasCanonicalLocalResidueKStar K F]

namespace FiberKaehlerLocalDatum

end FiberKaehlerLocalDatum

end ResidueObstruction

end AlgebraicCurve

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite ResidueTraceCompletion.ResidueCommutesWithCompletionTrace"
p2m_open "ModularCurve"

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.AlgebraicCurve Polynomial FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.Polynomial IntermediateField FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IntermediateField"

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

end ModularCurve

end

end

end

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.ModularCurve.FiberLocalizedPolarApprox AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.AlgebraicCurve.Place IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.IsDedekindDomain"

noncomputable section

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver diagonalHom_apply HasCanonicalLocalResidueKStar kaehlerResidueTerm algebraMap_mem_adicCompletionIntegers_iff exists_sub_mem_adicCompletionIntegers kaehlerPullback localResidueOnCompletion completionTraceAtPlace tateCommFinite tateResidueTraceCompatible_of_isSeparable tateAgreement tateChainRule"
p2m_open "AlgebraicCurve"

end AlgebraicCurve

end
end

end

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.AlgebraicCurve AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.AlgebraicCurve.Place LinearMap FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.LinearMap Submodule FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.ModularCurve.TateResidue"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite ResidueTraceCompletion.ResidueCommutesWithCompletionTrace"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "TateCommutatorFinite TateResidueAgreement TateResidueChainRule TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

end ModularCurve.TateResidue

end

end

end

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.AlgebraicCurve AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.ModularCurve.FiberLocalizedPolarApprox"
p2m_open "ModularCurve.ResidueTraceCompletion FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.ModularCurve.ResidueTraceCompletion ModularCurve.TateResidue FermatProofs.S_AlgebraicCurve_residueTraceCompletionCommute.ModularCurve.TateResidue"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite ResidueTraceCompletion.ResidueCommutesWithCompletionTrace"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "TateCommutatorFinite TateResidueAgreement TateResidueChainRule TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

section Wire

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]
variable [HasCanonicalLocalResidueKStar K E] [HasCanonicalLocalResidueKStar K F]

open FermatProofs.S_AlgebraicCurve_tateAgreement.AlgebraicCurve (localResidueOnCompletion_algebraMap)
theorem residueTraceCompletionCommute_of_tate
    [Nontrivial Ω[F⁄K]] [∀ w : Place K F, w.DCoordGenerates]
    [∀ u : Place K E, u.FiniteResidue]
    (hfinF : TateCommutatorFinite K F) (hfinE : TateCommutatorFinite K E)
    (hAF : TateResidueAgreement K F hfinF) (hAE : TateResidueAgreement K E hfinE)
    (hC : TateResidueChainRule K F E hfinF)
    (hT : TateResidueTraceCompatible K F E hfinF hfinE) :
    ResidueCommutesWithCompletionTrace K F E := by
  intro _ _ _ _ _ v _ w _ hw g

  unfold kaehlerResidueTerm
  rw [diagonalHom_apply]

  rw [← localResidueOnCompletion_algebraMap w
    (g * w.differentialCoeff (kaehlerPullback K F E v.dCoord))]

  have := hfinF w (algebraMap F w.adicCompletion
    (g * w.differentialCoeff (kaehlerPullback K F E v.dCoord)))
    (algebraMap F w.adicCompletion w.uniformizer)
  rw [← hAF w (algebraMap F w.adicCompletion
    (g * w.differentialCoeff (kaehlerPullback K F E v.dCoord)))]

  rw [map_mul]
  have := hfinF w (algebraMap F w.adicCompletion g)
    (algebraMap F w.adicCompletion (algebraMap E F v.uniformizer))
  rw [← hC v w hw (algebraMap F w.adicCompletion g)]

  have := hfinE v (completionTraceAtPlace v w hw g)
    (algebraMap E v.adicCompletion v.uniformizer)
  rw [hT v w hw g]

  rw [hAE v (completionTraceAtPlace v w hw g)]

end Wire

end ModularCurve.TateResidue

end

end

end

theorem _root_.AlgebraicCurve.residueTraceCompletionCommute
    {K F E : Type*} [Field K] [Field F] [Algebra K F]
    [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
    [Algebra.IsIntegral E F]
    [∀ u : AlgebraicCurve.Place K E, u.FiniteResidue]
    [AlgebraicCurve.IsCurveOver K F] [AlgebraicCurve.IsCurveOver K E] [PerfectField K]
    [Nontrivial Ω[F⁄K]] [∀ w : AlgebraicCurve.Place K F, w.DCoordGenerates]
    [Algebra.IsSeparable E F] :
    ModularCurve.ResidueTraceCompletion.ResidueCommutesWithCompletionTrace K F E :=
  let hF : ModularCurve.TateResidue.TateCommutatorFinite K F := AlgebraicCurve.tateCommFinite
  let hE : ModularCurve.TateResidue.TateCommutatorFinite K E := AlgebraicCurve.tateCommFinite
  ModularCurve.TateResidue.residueTraceCompletionCommute_of_tate hF hE
    (AlgebraicCurve.tateAgreement hF) (AlgebraicCurve.tateAgreement hE)
    (AlgebraicCurve.tateChainRule hF) (AlgebraicCurve.tateResidueTraceCompatible_of_isSeparable hF hE)
end S_AlgebraicCurve_residueTraceCompletionCommute
end FermatProofs
end

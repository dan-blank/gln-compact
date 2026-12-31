import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.RatFuncPlaces
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.IsCurveOver
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.TateResidue
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.AlgebraicCurves.ResidueTheoremRationalFunctions
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Residues.TateResidueChainRule
section
attribute [-ext] IsDedekindDomain.HeightOneSpectrum.adicCompletion.ext
namespace FermatProofs.TateResidueTraceCompatibility

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 6400000
set_option maxHeartbeats 12800000

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver HasCanonicalLocalResidueKStar Place.mem_restrict_iff Place.mem_fiber Place.restrict_mem_fiber algebraMap_mem_adicCompletionIntegers_iff completionTraceAtPlace"
p2m_open "AlgebraicCurve"
end AlgebraicCurve
namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver HasCanonicalLocalResidueKStar Place.mem_restrict_iff Place.mem_fiber Place.restrict_mem_fiber algebraMap_mem_adicCompletionIntegers_iff completionTraceAtPlace"
namespace ResidueFieldTraceCompat
p2m_open "AlgebraicCurve"
end AlgebraicCurve.ResidueFieldTraceCompat
namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver HasCanonicalLocalResidueKStar Place.mem_restrict_iff Place.mem_fiber Place.restrict_mem_fiber algebraMap_mem_adicCompletionIntegers_iff completionTraceAtPlace"
namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue heightOneSpectrum heightOneSpectrum_asIdeal ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring mk uniformizer ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap restrict mem_restrict_iff fiber mem_fiber restrict_mem_fiber adicCompletion adicCompletionIntegers placeCompletionComap valued_adicCompletionComap placeCompletionIntegersComap algebraAdicCompletionComap algebraMap_adicCompletionComap_eq placeCompletionRankOne placeCompletionAbsoluteValue placeCompletionComap_algebraMap_algebraMap placeCompletionLinearCombination denseRange_completionLinearCombination placeCompletionTraceOnField"
p2m_open "AlgebraicCurve.Place AlgebraicCurve"
end AlgebraicCurve.Place
namespace FLT
namespace CrossPlaceTraceDecomposition
end FLT.CrossPlaceTraceDecomposition
namespace Filter
p2m_export "Filter" "mem_bot ker mk pi mem_comap map_top mem_ker mem_top comap unique map_mono map"
p2m_open "Filter"
end Filter
namespace IsDedekindDomain
p2m_export "IsDedekindDomain" "HeightOneSpectrum.adicCompletionIntegers HeightOneSpectrum.adicCompletionIntegers.integers HeightOneSpectrum.ext mk HeightOneSpectrum"
p2m_open "IsDedekindDomain"
end IsDedekindDomain
namespace IsDedekindDomain
p2m_export "IsDedekindDomain" "HeightOneSpectrum.adicCompletionIntegers HeightOneSpectrum.adicCompletionIntegers.integers HeightOneSpectrum.ext mk HeightOneSpectrum"
namespace HeightOneSpectrum
p2m_export "IsDedekindDomain.HeightOneSpectrum" "valuation_of_algebraMap intValuation_le_pow_iff_mem isMaximal mk comap valuedAdicCompletion_eq_valuation' adicCompletion valuation adicCompletionIntegers valuedAdicCompletion_surjective adicCompletionIntegers.integers mem_integers_of_valuation_le_one denseRange_algebraMap intValuation completionIdeal adicCompletion.mem_completionIdeal_pow"
p2m_open "IsDedekindDomain.HeightOneSpectrum IsDedekindDomain"
end IsDedekindDomain.HeightOneSpectrum
namespace IsLocalRing
p2m_export "IsLocalRing" "ResidueField maximalIdeal maximalIdeal.isMaximal of_injective"
p2m_open "IsLocalRing"
end IsLocalRing
namespace KaehlerDifferential
p2m_export "KaehlerDifferential" "finite D map"
p2m_open "KaehlerDifferential"
end KaehlerDifferential
namespace LinearMap
p2m_export "LinearMap" "mulLeft_apply single_apply toMatrix mem_range range sub_apply coe_range rank add_apply trace_eq_matrix_trace ker_eq_bot range_zero restrictScalars_apply id sum_apply range_comp codRestrict zero_apply smul_apply mulLeft ker_comp trace_comp_comm' mk coe_coe id_apply pi proj ext comp isIntegral trace quotKerEquivRange finiteDimensional range_comp_le_range single comp_assoc restrictScalars ker proj_apply mem_ker comp_apply toMatrix_mulVec_repr mem_range_self restrict pi_apply"
p2m_open "LinearMap"
end LinearMap
namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace FiberCompletionSemilocal
p2m_open "ModularCurve"
end ModularCurve.FiberCompletionSemilocal
namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace FiberCompletionSeparable
p2m_open "ModularCurve"
end ModularCurve.FiberCompletionSeparable
namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace PlaceCompletionComparison
p2m_open "ModularCurve"
end ModularCurve.PlaceCompletionComparison
namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "finrankTrace tateComm tateComm_apply tateCommRestrict tateCommRestrict_apply tateCommTrace tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft tateRes TateCommutatorFinite TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"
end ModularCurve.TateResidue
namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace FiberLocalizedPolarApprox
p2m_open "ModularCurve"
end ModularCurve.FiberLocalizedPolarApprox
namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace PlaceCompletion₃
p2m_open "ModularCurve"
end ModularCurve.PlaceCompletion₃
namespace Module
p2m_export "Module" "Basis.repr_reindex_apply Injective Free.chooseBasis Free.ChooseBasisIndex isTorsionFree_iff_algebraMap_injective Basis.localizationLocalization_apply equiv Finite.equiv finrank Free mk IsTorsionFree free_of_finite_type_torsion_free' restrictScalars Basis.equivFun_apply IsNoetherian.finite Finite.of_submodule_quotient finBasis Basis.localizationLocalization_repr_algebraMap finrank_eq_card_chooseBasisIndex Basis.reindex_apply Basis"
p2m_open "Module"
end Module
namespace MonoidWithZeroHom
p2m_export "MonoidWithZeroHom" "id_apply id ext mk coe_coe coe_one comp_apply comp_assoc comp"
p2m_open "MonoidWithZeroHom"
end MonoidWithZeroHom
namespace Multiplicative
p2m_export "Multiplicative" "ext smul"
p2m_open "Multiplicative"
end Multiplicative
namespace NNReal
p2m_export "NNReal" "pi rpow_le_one rpow_natCast smul_def coe_pow coe_one rpow_mul coe_eq_zero rpow_one coe_nonneg"
p2m_open "NNReal"
end NNReal
namespace NumberField
p2m_export "NumberField" "mk"
p2m_open "NumberField"
end NumberField
namespace Pointwise
p2m_open "Pointwise"
end Pointwise
namespace Polynomial
p2m_export "Polynomial" "X coe_one aeval_map_algebraMap aeval_def algebraMap_eq unique aeval ext_iff toSubring coe_pow isLocalization map lifts_and_degree_eq_and_monic comp_assoc Monic comp coe_mul coe_sub Separable lifts_iff_coeff_lifts algebraMap_apply ext funext ring aeval_algHom_apply lifts Separable.map"
p2m_open "Polynomial"
end Polynomial
namespace Submodule
p2m_export "Submodule" "quotEquivOfEq inclusion mem_sup_right map_top smul_mem' mk smul_mem mem_bot coe_mem Quotient.mk span restrictScalars projectionOnto_apply_left restrictScalars_top mem_closure_iff Quotient.restrictScalarsEquiv mem_comap injective_subtype mem_top Quotient.equiv mem_span_singleton mkQ map_mono map_smul' equivMapOfInjective zero quotientQuotientEquivQuotient coe_eq_zero range_subtype Quotient.mk_surjective restrictScalars_mono map mem_inf inclusion_apply Quotient.mk_eq_zero exists_isCompl projectionOnto finiteDimensional_of_le closure_eq topEquiv smul_def mk_eq_zero restrictScalarsEquiv closed_of_finiteDimensional mkQ_apply pi ext subtype_apply ker_mkQ add comap finiteDimensional_sup liftQ mem_sup_left smul restrictScalars_mem"
p2m_open "Submodule"
end Submodule
namespace TensorProduct
p2m_export "TensorProduct" "congr lift mk ext tmul map Algebra.smul_def mk_surjective"
p2m_open "TensorProduct"
end TensorProduct
namespace Topology
p2m_open "Topology"
end Topology
namespace Valuation
p2m_export "Valuation" "norm_add_le map_add' valuationSubring ext mem_valuationSubring_iff map_sub map Integers.isIntegrallyClosed Integers IsRankOneDiscrete congr RankOne.hom restrict_le_iff coe_coe restrict norm_def comap restrict_eq_zero_iff mk map_sub_swap norm_nonneg RankOne isOpen_closedBall"
p2m_open "Valuation"
end Valuation
namespace Valuation
p2m_export "Valuation" "norm_add_le map_add' valuationSubring ext mem_valuationSubring_iff map_sub map Integers.isIntegrallyClosed Integers IsRankOneDiscrete congr RankOne.hom restrict_le_iff coe_coe restrict norm_def comap restrict_eq_zero_iff mk map_sub_swap norm_nonneg RankOne isOpen_closedBall"
namespace IsRankOneDiscrete
p2m_export "Valuation.IsRankOneDiscrete" "valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective mk"
p2m_open "Valuation.IsRankOneDiscrete Valuation"
end Valuation.IsRankOneDiscrete
namespace Valued
p2m_export "Valued" "mk toNormedField.norm_def v toNontriviallyNormedField toNormedField.norm_le_one_iff isOpen_closedBall toNormedField ResidueField maximalIdeal"
p2m_open "Valued"
end Valued
namespace WithZero
p2m_export "WithZero" "coe_one map coe_mul exp_eq_coe_ofAdd coe exp_ne_zero exp exp_zero lift coe_pow le exp_le_exp"
p2m_open "WithZero"
end WithZero
namespace WithZeroMulInt
p2m_export "WithZeroMulInt" "toNNReal"
p2m_open "WithZeroMulInt"
end WithZeroMulInt

section
namespace IsLocalRing p2m_export "IsLocalRing" "ResidueField maximalIdeal maximalIdeal.isMaximal of_injective" end IsLocalRing
attribute [local instance] FermatProofs.S_AlgebraicCurve_tateChainRule.instAlgebraSubtypeMemValuationSubring_fLT

end

section
section

set_option maxHeartbeats 6400000
set_option linter.unusedSectionVars false

p2m_open "LinearMap FermatProofs.TateResidueTraceCompatibility.LinearMap Submodule FermatProofs.TateResidueTraceCompatibility.Submodule"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "finrankTrace tateComm tateComm_apply tateCommRestrict tateCommRestrict_apply tateCommTrace tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft tateRes TateCommutatorFinite TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

end ModularCurve.TateResidue

end

end

end

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.TateResidueTraceCompatibility.IsDedekindDomain WithZero FermatProofs.TateResidueTraceCompatibility.WithZero IsLocalRing FermatProofs.TateResidueTraceCompatibility.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver HasCanonicalLocalResidueKStar Place.mem_restrict_iff Place.mem_fiber Place.restrict_mem_fiber algebraMap_mem_adicCompletionIntegers_iff completionTraceAtPlace"
p2m_open "AlgebraicCurve"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue heightOneSpectrum heightOneSpectrum_asIdeal ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring mk uniformizer ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap restrict mem_restrict_iff fiber mem_fiber restrict_mem_fiber adicCompletion adicCompletionIntegers placeCompletionComap valued_adicCompletionComap placeCompletionIntegersComap algebraAdicCompletionComap algebraMap_adicCompletionComap_eq placeCompletionRankOne placeCompletionAbsoluteValue placeCompletionComap_algebraMap_algebraMap placeCompletionLinearCombination denseRange_completionLinearCombination placeCompletionTraceOnField"
p2m_open "AlgebraicCurve.Place"

variable {K F}

variable (v : Place K F)

end Place

namespace Divisor
p2m_export "AlgebraicCurve.Divisor" "smul_def smul_apply"
p2m_open "AlgebraicCurve.Divisor"

variable {K F}

end Divisor

namespace Pic0
p2m_export "AlgebraicCurve.Pic0" "mk mk_surjective"
p2m_open "AlgebraicCurve.Pic0"

variable {K F}

end Pic0

namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue heightOneSpectrum heightOneSpectrum_asIdeal ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring mk uniformizer ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap restrict mem_restrict_iff fiber mem_fiber restrict_mem_fiber adicCompletion adicCompletionIntegers placeCompletionComap valued_adicCompletionComap placeCompletionIntegersComap algebraAdicCompletionComap algebraMap_adicCompletionComap_eq placeCompletionRankOne placeCompletionAbsoluteValue placeCompletionComap_algebraMap_algebraMap placeCompletionLinearCombination denseRange_completionLinearCombination placeCompletionTraceOnField"
p2m_open "AlgebraicCurve.Place"

p2m_open_scoped "Pointwise FermatProofs.TateResidueTraceCompatibility.Pointwise"

variable {K F}
variable (σ : F ≃ₐ[K] F)

variable (v : Place K F)

end Place

namespace Divisor
p2m_export "AlgebraicCurve.Divisor" "smul_def smul_apply"
p2m_open "AlgebraicCurve.Divisor"

p2m_open_scoped "Pointwise FermatProofs.TateResidueTraceCompatibility.Pointwise"

variable {K F}

end Divisor

namespace Pic0
p2m_export "AlgebraicCurve.Pic0" "mk mk_surjective"
p2m_open "AlgebraicCurve.Pic0"

p2m_open_scoped "Pointwise FermatProofs.TateResidueTraceCompatibility.Pointwise"

variable {K F}

end Pic0

namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue heightOneSpectrum heightOneSpectrum_asIdeal ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring mk uniformizer ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap restrict mem_restrict_iff fiber mem_fiber restrict_mem_fiber adicCompletion adicCompletionIntegers placeCompletionComap valued_adicCompletionComap placeCompletionIntegersComap algebraAdicCompletionComap algebraMap_adicCompletionComap_eq placeCompletionRankOne placeCompletionAbsoluteValue placeCompletionComap_algebraMap_algebraMap placeCompletionLinearCombination denseRange_completionLinearCombination placeCompletionTraceOnField"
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

p2m_open "IsDedekindDomain FermatProofs.TateResidueTraceCompatibility.IsDedekindDomain WithZero FermatProofs.TateResidueTraceCompatibility.WithZero IsLocalRing FermatProofs.TateResidueTraceCompatibility.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver HasCanonicalLocalResidueKStar Place.mem_restrict_iff Place.mem_fiber Place.restrict_mem_fiber algebraMap_mem_adicCompletionIntegers_iff completionTraceAtPlace"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue heightOneSpectrum heightOneSpectrum_asIdeal ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring mk uniformizer ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap restrict mem_restrict_iff fiber mem_fiber restrict_mem_fiber adicCompletion adicCompletionIntegers placeCompletionComap valued_adicCompletionComap placeCompletionIntegersComap algebraAdicCompletionComap algebraMap_adicCompletionComap_eq placeCompletionRankOne placeCompletionAbsoluteValue placeCompletionComap_algebraMap_algebraMap placeCompletionLinearCombination denseRange_completionLinearCombination placeCompletionTraceOnField"
p2m_open "AlgebraicCurve.Place"

section SinglePlace

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

private theorem _root_.AlgebraicCurve.Place.ord_nonneg_of_mem {f : F} (hf : f ∈ v.toValuationSubring) : 0 ≤ v.ord f :=
  _root_.AlgebraicCurve.Place.ord_nonneg_of_mem_placeCompletionAux v hf

p2m_export "AlgebraicCurve.Place" "ord_nonneg_of_mem"
private theorem _root_.AlgebraicCurve.Place.mem_of_ord_nonneg {f : F} (hf : f ≠ 0) (h : 0 ≤ v.ord f) :
    f ∈ v.toValuationSubring := _root_.AlgebraicCurve.Place.mem_of_ord_nonneg_localResidueAux v hf h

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

section

variable {F : Type*} [Field F]

namespace ValuationSubring p2m_export "ValuationSubring" "comap subtype mem_comap subtype_apply toSubring algebraMap_apply ext zero_mem mk mem_top mul_mem algebraMap_injective add_mem eq_top_iff valuation inclusion" end ValuationSubring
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

noncomputable section

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver HasCanonicalLocalResidueKStar Place.mem_restrict_iff Place.mem_fiber Place.restrict_mem_fiber algebraMap_mem_adicCompletionIntegers_iff completionTraceAtPlace"
p2m_open "AlgebraicCurve"

variable {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [Algebra.IsIntegral F F'] [HasPrincipalDivisors K F']

namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue heightOneSpectrum heightOneSpectrum_asIdeal ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring mk uniformizer ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap restrict mem_restrict_iff fiber mem_fiber restrict_mem_fiber adicCompletion adicCompletionIntegers placeCompletionComap valued_adicCompletionComap placeCompletionIntegersComap algebraAdicCompletionComap algebraMap_adicCompletionComap_eq placeCompletionRankOne placeCompletionAbsoluteValue placeCompletionComap_algebraMap_algebraMap placeCompletionLinearCombination denseRange_completionLinearCombination placeCompletionTraceOnField"
p2m_open "AlgebraicCurve.Place"

end Place

namespace Divisor
p2m_export "AlgebraicCurve.Divisor" "smul_def smul_apply"
p2m_open "AlgebraicCurve.Divisor"

end Divisor

namespace Divisor
p2m_export "AlgebraicCurve.Divisor" "smul_def smul_apply"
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

p2m_open "IsDedekindDomain FermatProofs.TateResidueTraceCompatibility.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.TateResidueTraceCompatibility.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.TateResidueTraceCompatibility.IsLocalRing WithZero FermatProofs.TateResidueTraceCompatibility.WithZero MonoidWithZeroHom FermatProofs.TateResidueTraceCompatibility.MonoidWithZeroHom"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver HasCanonicalLocalResidueKStar Place.mem_restrict_iff Place.mem_fiber Place.restrict_mem_fiber algebraMap_mem_adicCompletionIntegers_iff completionTraceAtPlace"
namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue heightOneSpectrum heightOneSpectrum_asIdeal ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring mk uniformizer ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap restrict mem_restrict_iff fiber mem_fiber restrict_mem_fiber adicCompletion adicCompletionIntegers placeCompletionComap valued_adicCompletionComap placeCompletionIntegersComap algebraAdicCompletionComap algebraMap_adicCompletionComap_eq placeCompletionRankOne placeCompletionAbsoluteValue placeCompletionComap_algebraMap_algebraMap placeCompletionLinearCombination denseRange_completionLinearCombination placeCompletionTraceOnField"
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

p2m_open "IsDedekindDomain FermatProofs.TateResidueTraceCompatibility.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.TateResidueTraceCompatibility.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.TateResidueTraceCompatibility.IsLocalRing WithZero FermatProofs.TateResidueTraceCompatibility.WithZero MonoidWithZeroHom FermatProofs.TateResidueTraceCompatibility.MonoidWithZeroHom"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver HasCanonicalLocalResidueKStar Place.mem_restrict_iff Place.mem_fiber Place.restrict_mem_fiber algebraMap_mem_adicCompletionIntegers_iff completionTraceAtPlace"
namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue heightOneSpectrum heightOneSpectrum_asIdeal ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring mk uniformizer ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap restrict mem_restrict_iff fiber mem_fiber restrict_mem_fiber adicCompletion adicCompletionIntegers placeCompletionComap valued_adicCompletionComap placeCompletionIntegersComap algebraAdicCompletionComap algebraMap_adicCompletionComap_eq placeCompletionRankOne placeCompletionAbsoluteValue placeCompletionComap_algebraMap_algebraMap placeCompletionLinearCombination denseRange_completionLinearCombination placeCompletionTraceOnField"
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

p2m_open "Polynomial FermatProofs.TateResidueTraceCompatibility.Polynomial IsLocalRing FermatProofs.TateResidueTraceCompatibility.IsLocalRing IsDedekindDomain FermatProofs.TateResidueTraceCompatibility.IsDedekindDomain"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver HasCanonicalLocalResidueKStar Place.mem_restrict_iff Place.mem_fiber Place.restrict_mem_fiber algebraMap_mem_adicCompletionIntegers_iff completionTraceAtPlace"
namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue heightOneSpectrum heightOneSpectrum_asIdeal ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring mk uniformizer ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap restrict mem_restrict_iff fiber mem_fiber restrict_mem_fiber adicCompletion adicCompletionIntegers placeCompletionComap valued_adicCompletionComap placeCompletionIntegersComap algebraAdicCompletionComap algebraMap_adicCompletionComap_eq placeCompletionRankOne placeCompletionAbsoluteValue placeCompletionComap_algebraMap_algebraMap placeCompletionLinearCombination denseRange_completionLinearCombination placeCompletionTraceOnField"
p2m_open "AlgebraicCurve.Place AlgebraicCurve"

section CompletionAlgebra

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

attribute [local instance] FermatProofs.S_AlgebraicCurve_tateChainRule.instAlgebraSubtypeMemValuationSubring_fLT
scoped instance instIsIntegrallyClosedAdicIntegers :
    IsIntegrallyClosed (W.restrict F).adicCompletionIntegers :=
  Valuation.Integers.isIntegrallyClosed
    (HeightOneSpectrum.adicCompletionIntegers.integers
      (K := F) (v := (W.restrict F).heightOneSpectrum))

theorem placeCompletionIntegersComap_injective :
    Function.Injective (placeCompletionIntegersComap F W) := by
  intro a b hab
  exact Subtype.ext ((placeCompletionComap F W).injective
    (congrArg Subtype.val hab))

scoped instance isTorsionFree_adicCompletionIntegers :
    Module.IsTorsionFree (W.restrict F).adicCompletionIntegers W.adicCompletionIntegers :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr
    (placeCompletionIntegersComap_injective F W)

end CompletionAlgebra

section SpectralSetup

p2m_open_scoped "Valued FermatProofs.TateResidueTraceCompatibility.Valued NNReal FermatProofs.TateResidueTraceCompatibility.NNReal WithZero FermatProofs.TateResidueTraceCompatibility.WithZero"

p2m_open "WithZeroMulInt FermatProofs.TateResidueTraceCompatibility.WithZeroMulInt Valuation.IsRankOneDiscrete FermatProofs.TateResidueTraceCompatibility.Valuation.IsRankOneDiscrete"

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (V : Place K F)

attribute [local instance] FermatProofs.S_AlgebraicCurve_tateChainRule.instAlgebraSubtypeMemValuationSubring_fLT
theorem norm_adicCompletion_eq (x : V.adicCompletion) :
    letI := placeCompletionRankOne V
    ‖x‖ = (WithZeroMulInt.toNNReal (two_ne_zero) (Valued.v x) : ℝ) := by
  let := placeCompletionRankOne V
  have h := valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective
    (V.heightOneSpectrum.valuedAdicCompletion_surjective F) x
  simp only [Valued.toNormedField.norm_def, Valuation.RankOne.hom]
  rw [← h]; rfl

end SpectralSetup

section AbsoluteValue

p2m_open_scoped "Valued FermatProofs.TateResidueTraceCompatibility.Valued NNReal FermatProofs.TateResidueTraceCompatibility.NNReal WithZero FermatProofs.TateResidueTraceCompatibility.WithZero"

p2m_open "WithZeroMulInt FermatProofs.TateResidueTraceCompatibility.WithZeroMulInt Valuation.IsRankOneDiscrete FermatProofs.TateResidueTraceCompatibility.Valuation.IsRankOneDiscrete"

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

theorem placeCompletionAbsoluteValue_extends (c : (W.restrict F).adicCompletion) :
    letI := placeCompletionRankOne (W.restrict F)
    placeCompletionAbsoluteValue F W
      (algebraMap (W.restrict F).adicCompletion W.adicCompletion c) = ‖c‖ := by
  let := placeCompletionRankOne (W.restrict F)
  let := placeCompletionRankOne W
  have hr : (0 : ℝ) < (W.ramificationIndex F : ℝ) :=
    Nat.cast_pos.mpr (W.ramificationIndex_pos (F := F))
  show ‖algebraMap (W.restrict F).adicCompletion W.adicCompletion c‖
      ^ ((W.ramificationIndex F : ℝ))⁻¹ = ‖c‖
  rw [norm_adicCompletion_eq W, norm_adicCompletion_eq (W.restrict F),
    algebraMap_adicCompletionComap_eq, valued_adicCompletionComap,
    map_pow, NNReal.coe_pow, ← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg _),
    mul_inv_cancel₀ hr.ne', Real.rpow_one]

end AbsoluteValue

section IntegralClosure

p2m_open_scoped "Valued FermatProofs.TateResidueTraceCompatibility.Valued NNReal FermatProofs.TateResidueTraceCompatibility.NNReal WithZero FermatProofs.TateResidueTraceCompatibility.WithZero"

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

attribute [local instance] FermatProofs.S_AlgebraicCurve_tateChainRule.instAlgebraSubtypeMemValuationSubring_fLT
theorem isIntegral_adicCompletionIntegers_of_algebraic
    [Algebra.IsAlgebraic (W.restrict F).adicCompletion W.adicCompletion]
    (x : W.adicCompletionIntegers) :
    _root_.IsIntegral (W.restrict F).adicCompletionIntegers x := by
  let := placeCompletionRankOne (W.restrict F)
  let := placeCompletionRankOne W
  let : NontriviallyNormedField (W.restrict F).adicCompletion :=
    Valued.toNontriviallyNormedField (W.restrict F).adicCompletion ℤᵐ⁰
  have : IsUltrametricDist (W.restrict F).adicCompletion :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (fun a b => Valuation.norm_add_le Valued.v a b)
  have hr : (0 : ℝ) < ((W.ramificationIndex F : ℝ))⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (W.ramificationIndex_pos (F := F)))

  have hxn : ‖(x : W.adicCompletion)‖ ≤ 1 :=
    (Valued.toNormedField.norm_le_one_iff).mpr x.2

  have hsn : spectralNorm (W.restrict F).adicCompletion W.adicCompletion
        (x : W.adicCompletion)
      = ‖(x : W.adicCompletion)‖ ^ ((W.ramificationIndex F : ℝ))⁻¹ :=
    (spectralNorm_unique_field_norm_ext (f := placeCompletionAbsoluteValue F W)
      (placeCompletionAbsoluteValue_extends F W) (x : W.adicCompletion)).symm

  have hspec : spectralValue (minpoly (W.restrict F).adicCompletion
      (x : W.adicCompletion)) ≤ 1 := by
    show spectralNorm (W.restrict F).adicCompletion W.adicCompletion
      (x : W.adicCompletion) ≤ 1
    rw [hsn]; exact Real.rpow_le_one (norm_nonneg _) hxn hr.le
  have hmon : (minpoly (W.restrict F).adicCompletion (x : W.adicCompletion)).Monic :=
    minpoly.monic (Algebra.IsAlgebraic.isAlgebraic
      (R := (W.restrict F).adicCompletion) (x : W.adicCompletion)).isIntegral

  have hlift : minpoly (W.restrict F).adicCompletion (x : W.adicCompletion)
      ∈ Polynomial.lifts (algebraMap (W.restrict F).adicCompletionIntegers
          (W.restrict F).adicCompletion) := by
    refine (Polynomial.lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_, ?_⟩, rfl⟩
    exact (Valued.toNormedField.norm_le_one_iff).mp
      ((spectralValue_le_one_iff hmon).mp hspec n)
  obtain ⟨P, hP, -, hPmon⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hmon

  have hxintW : _root_.IsIntegral (W.restrict F).adicCompletionIntegers (x : W.adicCompletion) := by
    refine ⟨P, hPmon, ?_⟩
    rw [← Polynomial.aeval_def,
      ← Polynomial.aeval_map_algebraMap (W.restrict F).adicCompletion, hP, minpoly.aeval]
  exact (isIntegral_algHom_iff
    (IsScalarTower.toAlgHom (W.restrict F).adicCompletionIntegers
      W.adicCompletionIntegers W.adicCompletion)
    Subtype.val_injective).mp hxintW

theorem isIntegralClosure_adicCompletionIntegers
    [Algebra.IsAlgebraic (W.restrict F).adicCompletion W.adicCompletion] :
    IsIntegralClosure W.adicCompletionIntegers (W.restrict F).adicCompletionIntegers
      W.adicCompletion where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {x} := by
    constructor
    · intro hx
      have hxW : _root_.IsIntegral W.adicCompletionIntegers x := hx.tower_top
      have : IsIntegrallyClosed W.adicCompletionIntegers :=
        Valuation.Integers.isIntegrallyClosed
          (HeightOneSpectrum.adicCompletionIntegers.integers
            (K := F') (v := W.heightOneSpectrum))
      exact IsIntegrallyClosed.isIntegral_iff.mp hxW
    · rintro ⟨y, rfl⟩
      exact (isIntegral_adicCompletionIntegers_of_algebraic F W y).map
        (IsScalarTower.toAlgHom (W.restrict F).adicCompletionIntegers
          W.adicCompletionIntegers W.adicCompletion)

end IntegralClosure

end AlgebraicCurve.Place
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"
end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

section
section

set_option synthInstance.maxHeartbeats 3200000
set_option maxHeartbeats 6400000

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.TateResidueTraceCompatibility.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.TateResidueTraceCompatibility.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.TateResidueTraceCompatibility.IsLocalRing WithZero FermatProofs.TateResidueTraceCompatibility.WithZero"

p2m_open_scoped "Valued FermatProofs.TateResidueTraceCompatibility.Valued WithZero FermatProofs.TateResidueTraceCompatibility.WithZero"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver HasCanonicalLocalResidueKStar Place.mem_restrict_iff Place.mem_fiber Place.restrict_mem_fiber algebraMap_mem_adicCompletionIntegers_iff completionTraceAtPlace"
namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue heightOneSpectrum heightOneSpectrum_asIdeal ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring mk uniformizer ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap restrict mem_restrict_iff fiber mem_fiber restrict_mem_fiber adicCompletion adicCompletionIntegers placeCompletionComap valued_adicCompletionComap placeCompletionIntegersComap algebraAdicCompletionComap algebraMap_adicCompletionComap_eq placeCompletionRankOne placeCompletionAbsoluteValue placeCompletionComap_algebraMap_algebraMap placeCompletionLinearCombination denseRange_completionLinearCombination placeCompletionTraceOnField"
p2m_open "AlgebraicCurve.Place AlgebraicCurve"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

section CompletionTrace

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

theorem completionTrace_extension_apply [FiniteDimensional F F'] (g : F') :
    placeCompletionTraceOnField F W g
      = Algebra.trace (W.restrict F).adicCompletion W.adicCompletion
          (algebraMap F' W.adicCompletion g) := rfl

end CompletionTrace
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

end AlgebraicCurve.Place
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"
end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

section
section

noncomputable section

p2m_open "KaehlerDifferential FermatProofs.TateResidueTraceCompatibility.KaehlerDifferential"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver HasCanonicalLocalResidueKStar Place.mem_restrict_iff Place.mem_fiber Place.restrict_mem_fiber algebraMap_mem_adicCompletionIntegers_iff completionTraceAtPlace"
p2m_open "AlgebraicCurve"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

namespace IsCurveOver
p2m_export "AlgebraicCurve.IsCurveOver" "mk"
p2m_open "AlgebraicCurve.IsCurveOver"

variable {K F}

end IsCurveOver
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue heightOneSpectrum heightOneSpectrum_asIdeal ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring mk uniformizer ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap restrict mem_restrict_iff fiber mem_fiber restrict_mem_fiber adicCompletion adicCompletionIntegers placeCompletionComap valued_adicCompletionComap placeCompletionIntegersComap algebraAdicCompletionComap algebraMap_adicCompletionComap_eq placeCompletionRankOne placeCompletionAbsoluteValue placeCompletionComap_algebraMap_algebraMap placeCompletionLinearCombination denseRange_completionLinearCombination placeCompletionTraceOnField"
p2m_open "AlgebraicCurve.Place"

variable {K F}
variable (v : Place K F)

end Place
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

variable {K F}

variable (K F)

end AlgebraicCurve
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
p2m_open "ModularCurve"

p2m_open "AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve"

end ModularCurve
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver HasCanonicalLocalResidueKStar Place.mem_restrict_iff Place.mem_fiber Place.restrict_mem_fiber algebraMap_mem_adicCompletionIntegers_iff completionTraceAtPlace"
p2m_open "AlgebraicCurve"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

end AlgebraicCurve
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
p2m_open "ModularCurve"

end ModularCurve
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"
end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.TateResidueTraceCompatibility.IsDedekindDomain WithZero FermatProofs.TateResidueTraceCompatibility.WithZero Module FermatProofs.TateResidueTraceCompatibility.Module IsLocalRing FermatProofs.TateResidueTraceCompatibility.IsLocalRing Module.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver HasCanonicalLocalResidueKStar Place.mem_restrict_iff Place.mem_fiber Place.restrict_mem_fiber algebraMap_mem_adicCompletionIntegers_iff completionTraceAtPlace"
p2m_open "AlgebraicCurve"

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue heightOneSpectrum heightOneSpectrum_asIdeal ord ord_one ord_mul ord_inv ord_coe_irreducible ord_zpow ord_unit_smul_zpow exists_unit_mul_zpow ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring mk uniformizer ramificationIndex ramificationIndex_pos exists_ord_eq_ramificationIndex ramificationIndex_dvd_ord irreducible_mk_comap restrict mem_restrict_iff fiber mem_fiber restrict_mem_fiber adicCompletion adicCompletionIntegers placeCompletionComap valued_adicCompletionComap placeCompletionIntegersComap algebraAdicCompletionComap algebraMap_adicCompletionComap_eq placeCompletionRankOne placeCompletionAbsoluteValue placeCompletionComap_algebraMap_algebraMap placeCompletionLinearCombination denseRange_completionLinearCombination placeCompletionTraceOnField"
p2m_open "AlgebraicCurve.Place"

variable (v : Place K F)

p2m_export "AlgebraicCurve.Place" "uniformizerSubring"
p2m_export "AlgebraicCurve.Place" "uniformizer_mem"
end Place
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

variable [HasCanonicalLocalResidueKStar K F]

end AlgebraicCurve
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberLocalizedPolarApprox AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place IsDedekindDomain FermatProofs.TateResidueTraceCompatibility.IsDedekindDomain"

noncomputable section

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor HasPrincipalDivisors Pic0 IsCurveOver HasCanonicalLocalResidueKStar Place.mem_restrict_iff Place.mem_fiber Place.restrict_mem_fiber algebraMap_mem_adicCompletionIntegers_iff completionTraceAtPlace"
p2m_open "AlgebraicCurve"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

end AlgebraicCurve
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"
end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place LinearMap FermatProofs.TateResidueTraceCompatibility.LinearMap Submodule FermatProofs.TateResidueTraceCompatibility.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "finrankTrace tateComm tateComm_apply tateCommRestrict tateCommRestrict_apply tateCommTrace tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft tateRes TateCommutatorFinite TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

end ModularCurve.TateResidue
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place LinearMap FermatProofs.TateResidueTraceCompatibility.LinearMap Submodule FermatProofs.TateResidueTraceCompatibility.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"
p2m_open "IsDedekindDomain FermatProofs.TateResidueTraceCompatibility.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.TateResidueTraceCompatibility.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.TateResidueTraceCompatibility.IsLocalRing"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "finrankTrace tateComm tateComm_apply tateCommRestrict tateCommRestrict_apply tateCommTrace tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft tateRes TateCommutatorFinite TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

end ModularCurve.TateResidue
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

section
section

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 1600000

p2m_open_scoped "WithZero FermatProofs.TateResidueTraceCompatibility.WithZero Multiplicative FermatProofs.TateResidueTraceCompatibility.Multiplicative Topology FermatProofs.TateResidueTraceCompatibility.Topology"
p2m_open "Filter FermatProofs.TateResidueTraceCompatibility.Filter"

namespace IsDedekindDomain
p2m_export "IsDedekindDomain" "HeightOneSpectrum.adicCompletionIntegers HeightOneSpectrum.adicCompletionIntegers.integers HeightOneSpectrum.ext mk HeightOneSpectrum"
namespace HeightOneSpectrum
p2m_export "IsDedekindDomain.HeightOneSpectrum" "valuation_of_algebraMap intValuation_le_pow_iff_mem isMaximal mk comap valuedAdicCompletion_eq_valuation' adicCompletion valuation adicCompletionIntegers valuedAdicCompletion_surjective adicCompletionIntegers.integers mem_integers_of_valuation_le_one denseRange_algebraMap intValuation completionIdeal adicCompletion.mem_completionIdeal_pow"
p2m_open "IsDedekindDomain.HeightOneSpectrum IsDedekindDomain"

variable {A : Type*} (K : Type*) [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    [IsDedekindDomain A] (v : HeightOneSpectrum A)

namespace adicCompletion
p2m_export "IsDedekindDomain.HeightOneSpectrum.adicCompletion" "mem_completionIdeal_pow"
p2m_open "IsDedekindDomain.HeightOneSpectrum.adicCompletion"

local notation "vK" => (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)

end adicCompletion
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

end IsDedekindDomain.HeightOneSpectrum
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.TateResidueTraceCompatibility.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.TateResidueTraceCompatibility.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.TateResidueTraceCompatibility.IsLocalRing WithZero FermatProofs.TateResidueTraceCompatibility.WithZero"
p2m_open "FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletion₃ AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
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
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place"

end ModularCurve.PlaceCompletionComparison
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"
end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place LinearMap FermatProofs.TateResidueTraceCompatibility.LinearMap Submodule FermatProofs.TateResidueTraceCompatibility.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"
p2m_open "IsDedekindDomain FermatProofs.TateResidueTraceCompatibility.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.TateResidueTraceCompatibility.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.TateResidueTraceCompatibility.IsLocalRing"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "finrankTrace tateComm tateComm_apply tateCommRestrict tateCommRestrict_apply tateCommTrace tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft tateRes TateCommutatorFinite TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end ModularCurve.TateResidue
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place LinearMap FermatProofs.TateResidueTraceCompatibility.LinearMap Submodule FermatProofs.TateResidueTraceCompatibility.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "finrankTrace tateComm tateComm_apply tateCommRestrict tateCommRestrict_apply tateCommTrace tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft tateRes TateCommutatorFinite TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

section AgreementReduce

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (tateProj_of_mem)
theorem principalPart_mul_zero_of_mem_integers
    {gh : u.adicCompletion} (hgh : gh ∈ u.adicCompletionIntegers)
    {a : u.adicCompletion} (ha : a ∈ u.adicCompletionIntegers) :
    gh * a - tateProj u (gh * a) = 0 := by
  rw [tateProj_of_mem u (mul_mem hgh ha), sub_self]

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (range_tateProj)
theorem tateCommRestrict_single_term
    {gh : u.adicCompletion} (hgh : gh ∈ u.adicCompletionIntegers)
    (fh : u.adicCompletion) (a : LinearMap.range (tateProj u)) :
    (tateCommRestrict (tateProj u) (completionMulLeft u fh) (completionMulLeft u gh) a : u.adicCompletion)
      = tateProj u (gh * (fh * (a : u.adicCompletion)
          - tateProj u (fh * (a : u.adicCompletion)))) := by
  have haInt : (a : u.adicCompletion) ∈ u.adicCompletionIntegers :=
    (range_tateProj u ▸ a.2 : (a : u.adicCompletion) ∈ adicIntegersKSubmod u)
  have hcomm : completionMulLeft u fh ∘ₗ completionMulLeft u gh = completionMulLeft u gh ∘ₗ completionMulLeft u fh := by
    refine LinearMap.ext fun x => ?_; show fh * (gh * x) = gh * (fh * x); ring
  rw [tateCommRestrict_apply, tateComm_eq_of_commute hcomm]
  show tateProj u (gh * (fh * ↑a - tateProj u (fh * ↑a)))
      - tateProj u (fh * (gh * ↑a - tateProj u (gh * ↑a)))
    = tateProj u (gh * (fh * ↑a - tateProj u (fh * ↑a)))
  rw [principalPart_mul_zero_of_mem_integers u hgh haInt, mul_zero, _root_.map_zero, sub_zero]

end AgreementReduce
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end ModularCurve.TateResidue
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place LinearMap FermatProofs.TateResidueTraceCompatibility.LinearMap Submodule FermatProofs.TateResidueTraceCompatibility.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "finrankTrace tateComm tateComm_apply tateCommRestrict tateCommRestrict_apply tateCommTrace tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft tateRes TateCommutatorFinite TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end ModularCurve.TateResidue
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place LinearMap FermatProofs.TateResidueTraceCompatibility.LinearMap Submodule FermatProofs.TateResidueTraceCompatibility.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "finrankTrace tateComm tateComm_apply tateCommRestrict tateCommRestrict_apply tateCommTrace tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft tateRes TateCommutatorFinite TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

section DeltaLemmas

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (pA pA' : V →ₗ[K] V)

structure SameRangeProjectors : Prop where
  projector_idem : ∀ x, pA (pA x) = pA x
  idem_pA' : ∀ x, pA' (pA' x) = pA' x
  range_eq : LinearMap.range pA = LinearMap.range pA'

variable {pA pA'}

theorem projector_fixes_range (h : SameRangeProjectors pA pA') :
    ∀ x ∈ LinearMap.range pA, pA x = x := by
  rintro x ⟨y, rfl⟩; exact h.projector_idem y

theorem pA'_fixes_range (h : SameRangeProjectors pA pA') :
    ∀ x ∈ LinearMap.range pA, pA' x = x := by
  rintro x hx
  rw [h.range_eq] at hx
  obtain ⟨y, rfl⟩ := hx
  exact h.idem_pA' y

theorem delta_zero_on_range (h : SameRangeProjectors pA pA')
    {x : V} (hx : x ∈ LinearMap.range pA) :
    (pA - pA') x = 0 := by
  simp only [LinearMap.sub_apply, projector_fixes_range h x hx, pA'_fixes_range h x hx, sub_self]

theorem delta_range_subset (h : SameRangeProjectors pA pA')
    (x : V) : (pA - pA') x ∈ LinearMap.range pA := by
  simp only [LinearMap.sub_apply]
  refine sub_mem (LinearMap.mem_range_self pA x) ?_
  rw [h.range_eq]; exact LinearMap.mem_range_self pA' x

end DeltaLemmas
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

section Mint

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

def TateResidueProjectorIndependence : Prop :=
  ∀ (u : Place K L) (pA' : u.adicCompletion →ₗ[K] u.adicCompletion),
    SameRangeProjectors (tateProj u) pA' →
    ∀ (fh gh : u.adicCompletion), gh ∈ u.adicCompletionIntegers →
    ∀ [FiniteDimensional K (LinearMap.range
        (tateCommRestrict (tateProj u) (completionMulLeft u fh) (completionMulLeft u gh)))]
      [FiniteDimensional K (LinearMap.range
        (tateCommRestrict pA' (completionMulLeft u fh) (completionMulLeft u gh)))],
    tateCommTrace (tateProj u) (completionMulLeft u fh) (completionMulLeft u gh)
      = tateCommTrace pA' (completionMulLeft u fh) (completionMulLeft u gh)

end Mint
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

section DiffComputation

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)
variable (pA' : u.adicCompletion →ₗ[K] u.adicCompletion)

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (range_tateProj tateProj_of_mem)
theorem tateCommRestrict_diff
    (h : SameRangeProjectors (tateProj u) pA')
    {gh : u.adicCompletion} (hgh : gh ∈ u.adicCompletionIntegers)
    (fh : u.adicCompletion) (a : LinearMap.range (tateProj u)) :
    (tateCommRestrict (tateProj u) (completionMulLeft u fh) (completionMulLeft u gh) a : u.adicCompletion)
      - tateComm pA' (completionMulLeft u fh) (completionMulLeft u gh) (a : u.adicCompletion)
      = (tateProj u - pA') (gh * fh * (a : u.adicCompletion))
        - gh * (tateProj u - pA') (fh * (a : u.adicCompletion)) := by

  have haO : (a : u.adicCompletion) ∈ u.adicCompletionIntegers :=
    (range_tateProj u ▸ a.2 : (a : u.adicCompletion) ∈ adicIntegersKSubmod u)

  have hmemO_of_rangeP : ∀ {x : u.adicCompletion},
      x ∈ LinearMap.range (tateProj u) → x ∈ u.adicCompletionIntegers := fun {x} hx =>
    (range_tateProj u ▸ hx : x ∈ adicIntegersKSubmod u)
  have hmemP_of_O : ∀ {x : u.adicCompletion},
      x ∈ u.adicCompletionIntegers → x ∈ LinearMap.range (tateProj u) := fun {x} hx => by
    rw [range_tateProj u]; exact hx

  rw [tateCommRestrict_single_term u hgh fh a]

  have hcomm : completionMulLeft u fh ∘ₗ completionMulLeft u gh = completionMulLeft u gh ∘ₗ completionMulLeft u fh := by
    refine LinearMap.ext fun x => ?_; show fh * (gh * x) = gh * (fh * x); ring
  have hghaP : gh * (a : u.adicCompletion) ∈ LinearMap.range (tateProj u) :=
    hmemP_of_O (mul_mem hgh haO)
  have hpA'_gha : pA' (gh * (a : u.adicCompletion)) = gh * (a : u.adicCompletion) :=
    pA'_fixes_range h _ hghaP
  have hpA'_single :
      tateComm pA' (completionMulLeft u fh) (completionMulLeft u gh) (a : u.adicCompletion)
      = pA' (gh * (fh * (a : u.adicCompletion)
          - pA' (fh * (a : u.adicCompletion)))) := by
    rw [tateComm_eq_of_commute hcomm]
    show pA' (gh * (fh * ↑a - pA' (fh * ↑a)))
        - pA' (fh * (gh * ↑a - pA' (gh * ↑a)))
      = pA' (gh * (fh * ↑a - pA' (fh * ↑a)))
    rw [hpA'_gha, sub_self, mul_zero, _root_.map_zero, sub_zero]
  rw [hpA'_single]

  set fa := fh * (a : u.adicCompletion)

  have hPfaO : tateProj u fa ∈ u.adicCompletionIntegers :=
    hmemO_of_rangeP (LinearMap.mem_range_self (tateProj u) fa)
  have hPfaO' : pA' fa ∈ u.adicCompletionIntegers :=
    hmemO_of_rangeP (h.range_eq ▸ LinearMap.mem_range_self pA' fa)

  have hghPfa : tateProj u (gh * tateProj u fa) = gh * tateProj u fa :=
    tateProj_of_mem u (mul_mem hgh hPfaO)
  have hghPfa' : pA' (gh * pA' fa) = gh * pA' fa :=
    pA'_fixes_range h _ (hmemP_of_O (mul_mem hgh hPfaO'))

  rw [mul_sub, map_sub, mul_sub, map_sub, hghPfa, hghPfa']
  simp only [LinearMap.sub_apply]
  rw [show gh * fh * (a : u.adicCompletion) = gh * fa from (mul_assoc gh fh _).symm ▸ rfl]
  ring

end DiffComputation
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end ModularCurve.TateResidue
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

p2m_open "AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place LinearMap FermatProofs.TateResidueTraceCompatibility.LinearMap Submodule FermatProofs.TateResidueTraceCompatibility.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "finrankTrace tateComm tateComm_apply tateCommRestrict tateCommRestrict_apply tateCommTrace tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft tateRes TateCommutatorFinite TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end ModularCurve.TateResidue
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place LinearMap FermatProofs.TateResidueTraceCompatibility.LinearMap Submodule FermatProofs.TateResidueTraceCompatibility.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"
p2m_open "IsDedekindDomain FermatProofs.TateResidueTraceCompatibility.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.TateResidueTraceCompatibility.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.TateResidueTraceCompatibility.IsLocalRing"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "finrankTrace tateComm tateComm_apply tateCommRestrict tateCommRestrict_apply tateCommTrace tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft tateRes TateCommutatorFinite TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end ModularCurve.TateResidue
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place LinearMap FermatProofs.TateResidueTraceCompatibility.LinearMap Submodule FermatProofs.TateResidueTraceCompatibility.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"
p2m_open "IsDedekindDomain FermatProofs.TateResidueTraceCompatibility.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.TateResidueTraceCompatibility.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.TateResidueTraceCompatibility.IsLocalRing"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "finrankTrace tateComm tateComm_apply tateCommRestrict tateCommRestrict_apply tateCommTrace tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft tateRes TateCommutatorFinite TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end ModularCurve.TateResidue
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section
section

set_option maxHeartbeats 12800000
set_option synthInstance.maxHeartbeats 6400000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

p2m_open "AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place LinearMap FermatProofs.TateResidueTraceCompatibility.LinearMap Submodule FermatProofs.TateResidueTraceCompatibility.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "finrankTrace tateComm tateComm_apply tateCommRestrict tateCommRestrict_apply tateCommTrace tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft tateRes TateCommutatorFinite TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

section DeltaQuotFactor

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {pA pA' : V →ₗ[K] V}

def deltaQuotFactor (h : SameRangeProjectors pA pA') :
    (V ⧸ LinearMap.range pA) →ₗ[K] LinearMap.range pA :=
  (LinearMap.range pA).liftQ
    (LinearMap.codRestrict (LinearMap.range pA) (pA - pA') (delta_range_subset h))
    (fun x hx => by
      apply Subtype.ext
      exact delta_zero_on_range h hx)

theorem deltaQuotFactor_apply (h : SameRangeProjectors pA pA') (x : V) :
    (deltaQuotFactor h (Submodule.Quotient.mk x) : V) = (pA - pA') x := rfl

end DeltaQuotFactor
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section DiffTraceZero

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)
variable (pA' : u.adicCompletion →ₗ[K] u.adicCompletion)

def TateCommutatorFiniteRankGeneral : Prop :=
  ∀ (h : SameRangeProjectors (tateProj u) pA') (fh gh : u.adicCompletion),
    FiniteDimensional K
      (LinearMap.range (tateCommRestrict pA' (completionMulLeft u fh) (completionMulLeft u gh)))

end DiffTraceZero
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end ModularCurve.TateResidue
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section
section

set_option maxHeartbeats 12800000
set_option synthInstance.maxHeartbeats 6400000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

p2m_open "AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place LinearMap FermatProofs.TateResidueTraceCompatibility.LinearMap Submodule FermatProofs.TateResidueTraceCompatibility.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "finrankTrace tateComm tateComm_apply tateCommRestrict tateCommRestrict_apply tateCommTrace tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft tateRes TateCommutatorFinite TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end ModularCurve.TateResidue
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section
section

set_option maxHeartbeats 12800000
set_option synthInstance.maxHeartbeats 6400000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

p2m_open "AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place LinearMap FermatProofs.TateResidueTraceCompatibility.LinearMap Submodule FermatProofs.TateResidueTraceCompatibility.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "finrankTrace tateComm tateComm_apply tateCommRestrict tateCommRestrict_apply tateCommTrace tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft tateRes TateCommutatorFinite TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

section KerInf

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)
variable (pA' : u.adicCompletion →ₗ[K] u.adicCompletion)

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (range_tateProj)
theorem ker_pA'_inf_integers (h : SameRangeProjectors (tateProj u) pA') :
    LinearMap.ker pA' ⊓ adicIntegersKSubmod u = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨hker, hint⟩ := Submodule.mem_inf.mp hx
  have h0 : pA' x = 0 := LinearMap.mem_ker.mp hker

  have hxR : x ∈ LinearMap.range (tateProj u) := by rw [range_tateProj u]; exact hint

  have hpAx : pA' x = x := pA'_fixes_range h x hxR
  rw [Submodule.mem_bot, ← hpAx, h0]

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (poleWindowKSubmod tateResidue_poleWindowFinite)
theorem finiteDimensional_ker_pA'_inf_poleWindow
    (h : SameRangeProjectors (tateProj u) pA')
    [u.FiniteResidue] (πh : u.adicCompletionIntegers) (hπh : Irreducible πh) (M : ℕ) :
    FiniteDimensional K
      ((LinearMap.ker pA' ⊓ poleWindowKSubmod u πh M : Submodule K _)) := by
  have := tateResidue_poleWindowFinite (K := K) (L := L) u πh hπh M
  set A := adicIntegersKSubmod u
  set P := poleWindowKSubmod u πh M
  let A' : Submodule K P := A.comap P.subtype
  let ι : (LinearMap.ker pA' ⊓ P : Submodule K _) →ₗ[K] P ⧸ A' :=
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
      rw [← ker_pA'_inf_integers u pA' h]; exact Submodule.mem_inf.mpr ⟨hxk, hxA⟩
    exact (Submodule.mem_bot K).mp hbot
  exact Subtype.ext hx0

end KerInf
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section Discharge

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)
variable (pA' : u.adicCompletion →ₗ[K] u.adicCompletion)
variable [∀ u : Place K L, u.FiniteResidue]

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (adicIntegersKSubmod_le_poleWindowKSubmod lmul_adicIntegers_subset_poleWindow poleWindowKSubmod range_tateProj tateResidue_clearPole)
theorem finiteDimensional_principalPart_pA'_range
    (h : SameRangeProjectors (tateProj u) pA') (fh : u.adicCompletion) :
    FiniteDimensional K
      (LinearMap.range
        ((LinearMap.id - pA') ∘ₗ completionMulLeft u fh ∘ₗ (adicIntegersKSubmod u).subtype)) := by
  obtain ⟨πh, hπh⟩ := IsDiscreteValuationRing.exists_irreducible u.adicCompletionIntegers
  obtain ⟨M, hfhM⟩ := tateResidue_clearPole u πh hπh fh
  have := finiteDimensional_ker_pA'_inf_poleWindow u pA' h πh hπh M
  apply Submodule.finiteDimensional_of_le
    (S₂ := LinearMap.ker pA' ⊓ poleWindowKSubmod u πh M)
  rintro x ⟨a, rfl⟩
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  ·
    rw [LinearMap.mem_ker]
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Submodule.subtype_apply, map_sub]
    exact sub_eq_zero.mpr (h.idem_pA' _).symm
  ·
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Submodule.subtype_apply]
    refine sub_mem ?_ ?_
    · exact lmul_adicIntegers_subset_poleWindow u fh πh M hfhM ⟨a, a.2, rfl⟩
    · refine adicIntegersKSubmod_le_poleWindowKSubmod u πh M ?_
      have heq : LinearMap.range pA' = adicIntegersKSubmod u := by
        rw [← h.range_eq, range_tateProj u]
      exact heq.le (LinearMap.mem_range_self pA' _)

theorem tateResidue_commFiniteGen :
    TateCommutatorFiniteRankGeneral u pA' := by
  intro h fh gh

  have h3f := finiteDimensional_principalPart_pA'_range u pA' h fh
  have h3g := finiteDimensional_principalPart_pA'_range u pA' h gh
  set qf := (LinearMap.id - pA') ∘ₗ completionMulLeft u fh ∘ₗ (adicIntegersKSubmod u).subtype
  set qg := (LinearMap.id - pA') ∘ₗ completionMulLeft u gh ∘ₗ (adicIntegersKSubmod u).subtype
  set Wf := LinearMap.range qf
  set Wg := LinearMap.range qg

  set S₂ : Submodule K u.adicCompletion :=
    Submodule.map (pA' ∘ₗ completionMulLeft u gh) Wf ⊔ Submodule.map (pA' ∘ₗ completionMulLeft u fh) Wg with hS₂
  have : FiniteDimensional K S₂ := by
    have : FiniteDimensional K (Submodule.map (pA' ∘ₗ completionMulLeft u gh) Wf : Submodule K _) :=
      inferInstance
    have : FiniteDimensional K (Submodule.map (pA' ∘ₗ completionMulLeft u fh) Wg : Submodule K _) :=
      inferInstance
    exact Submodule.finiteDimensional_sup _ _

  set R := LinearMap.range (tateCommRestrict pA' (completionMulLeft u fh) (completionMulLeft u gh))
  suffices himg : Submodule.map (LinearMap.range pA').subtype R ≤ S₂ by
    have : FiniteDimensional K (Submodule.map (LinearMap.range pA').subtype R) :=
      Submodule.finiteDimensional_of_le himg
    exact (Submodule.equivMapOfInjective (LinearMap.range pA').subtype
        (LinearMap.range pA').injective_subtype R).symm.finiteDimensional

  rintro x ⟨y, hyR, rfl⟩
  obtain ⟨a, rfl⟩ := hyR

  have heq : LinearMap.range pA' = adicIntegersKSubmod u := by
    rw [← h.range_eq, range_tateProj u]
  have haO : (a : u.adicCompletion) ∈ adicIntegersKSubmod u := heq.le a.2
  set aO : adicIntegersKSubmod u := ⟨(a : u.adicCompletion), haO⟩
  have hcomm : completionMulLeft u fh ∘ₗ completionMulLeft u gh = completionMulLeft u gh ∘ₗ completionMulLeft u fh := by
    refine LinearMap.ext fun y' => ?_; show fh * (gh * y') = gh * (fh * y'); ring

  show (tateCommRestrict pA' (completionMulLeft u fh) (completionMulLeft u gh) a : u.adicCompletion) ∈ S₂
  rw [show (tateCommRestrict pA' (completionMulLeft u fh) (completionMulLeft u gh) a : u.adicCompletion)
      = tateComm pA' (completionMulLeft u fh) (completionMulLeft u gh) (a : u.adicCompletion) from rfl,
    tateComm_eq_of_commute hcomm]

  refine sub_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · exact ⟨qf aO, ⟨aO, rfl⟩, rfl⟩
  · exact ⟨qg aO, ⟨aO, rfl⟩, rfl⟩

end Discharge
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end ModularCurve.TateResidue
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section
section

set_option maxHeartbeats 12800000
set_option synthInstance.maxHeartbeats 6400000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

p2m_open "AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place LinearMap FermatProofs.TateResidueTraceCompatibility.LinearMap Submodule FermatProofs.TateResidueTraceCompatibility.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "finrankTrace tateComm tateComm_apply tateCommRestrict tateCommRestrict_apply tateCommTrace tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft tateRes TateCommutatorFinite TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section ConjInvariance

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
variable [AddCommGroup N] [Module K N]

theorem range_conj_eq_map (e : M ≃ₗ[K] N) (φ : M →ₗ[K] M) :
    LinearMap.range (e.conj φ) = (LinearMap.range φ).map (e : M →ₗ[K] N) := by
  rw [LinearEquiv.conj_apply, LinearMap.range_comp, LinearEquiv.range,
    Submodule.map_top, LinearMap.range_comp]

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (finrankTrace_comp_comm finrankTrace_congr)
theorem finrankTrace_conj (e : M ≃ₗ[K] N) (φ : M →ₗ[K] M)
    [hφ : FiniteDimensional K (LinearMap.range φ)] :
    haveI : FiniteDimensional K (LinearMap.range (e.conj φ)) := by
      rw [range_conj_eq_map]
      exact (Submodule.equivMapOfInjective _ e.injective _).finiteDimensional
    finrankTrace (e.conj φ) = finrankTrace φ := by

  have hgf : ((e : M →ₗ[K] N) ∘ₗ φ) ∘ₗ (e.symm : N →ₗ[K] M) = e.conj φ := by
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.conj_apply]
  have hfg : (e.symm : N →ₗ[K] M) ∘ₗ ((e : M →ₗ[K] N) ∘ₗ φ) = φ := by
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have : FiniteDimensional K
      (LinearMap.range (((e : M →ₗ[K] N) ∘ₗ φ) ∘ₗ (e.symm : N →ₗ[K] M))) := by
    rw [hgf, range_conj_eq_map]
    exact (Submodule.equivMapOfInjective _ e.injective _).finiteDimensional
  have : FiniteDimensional K
      (LinearMap.range ((e.symm : N →ₗ[K] M) ∘ₗ ((e : M →ₗ[K] N) ∘ₗ φ))) := by
    rw [hfg]; exact hφ
  have hcyc := finrankTrace_comp_comm (e.symm : N →ₗ[K] M) ((e : M →ₗ[K] N) ∘ₗ φ)

  have hconj : FiniteDimensional K (LinearMap.range (e.conj φ)) := by
    rw [range_conj_eq_map]
    exact (Submodule.equivMapOfInjective _ e.injective _).finiteDimensional
  exact (finrankTrace_congr hgf.symm).trans (hcyc.trans (finrankTrace_congr hfg))

end ConjInvariance
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section TermMaps

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (alphaMap)
theorem alphaMap_apply (c : u.adicCompletion) (a : LinearMap.range (tateProj u)) :
    alphaMap u c a = Submodule.Quotient.mk (c * (a : u.adicCompletion)) := rfl

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (range_tateProj)
def mulOnRange {gh : u.adicCompletion} (hgh : gh ∈ u.adicCompletionIntegers) :
    LinearMap.range (tateProj u) →ₗ[K] LinearMap.range (tateProj u) :=
  (completionMulLeft u gh).restrict (fun x hx => by
    have hxO : x ∈ u.adicCompletionIntegers :=
      (range_tateProj u ▸ hx : x ∈ adicIntegersKSubmod u)
    have hghx : gh * x ∈ u.adicCompletionIntegers := mul_mem hgh hxO
    rw [range_tateProj u]
    exact (show gh * x ∈ adicIntegersKSubmod u from hghx))

theorem mulOnRange_apply {gh : u.adicCompletion} (hgh : gh ∈ u.adicCompletionIntegers)
    (a : LinearMap.range (tateProj u)) :
    (mulOnRange u hgh a : u.adicCompletion) = gh * (a : u.adicCompletion) := rfl

variable [u.FiniteResidue]

end TermMaps
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section Cyclicity

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)
variable [u.FiniteResidue]
variable {pA' : u.adicCompletion →ₗ[K] u.adicCompletion}

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (alphaMap finiteDimensional_range_alphaMap)
scoped instance instFinDimRangeDeltaAlpha (h : SameRangeProjectors (tateProj u) pA')
    (c : u.adicCompletion) :
    FiniteDimensional K (LinearMap.range (deltaQuotFactor h ∘ₗ alphaMap u c)) := by
  have := finiteDimensional_range_alphaMap u c
  rw [LinearMap.range_comp]
  infer_instance

scoped instance instFinDimRangeMulDeltaAlpha (h : SameRangeProjectors (tateProj u) pA')
    (c : u.adicCompletion) {gh : u.adicCompletion} (hgh : gh ∈ u.adicCompletionIntegers) :
    FiniteDimensional K
      (LinearMap.range (mulOnRange u hgh ∘ₗ deltaQuotFactor h ∘ₗ alphaMap u c)) := by
  have := finiteDimensional_range_alphaMap u c
  rw [LinearMap.range_comp, LinearMap.range_comp]
  infer_instance

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (finrankTrace_comp_comm finrankTrace_congr)
theorem finrankTrace_term_eq (h : SameRangeProjectors (tateProj u) pA')
    (fh : u.adicCompletion) {gh : u.adicCompletion} (hgh : gh ∈ u.adicCompletionIntegers) :
    finrankTrace (deltaQuotFactor h ∘ₗ alphaMap u (gh * fh))
      = finrankTrace (mulOnRange u hgh ∘ₗ deltaQuotFactor h ∘ₗ alphaMap u fh) := by

  set dQ := deltaQuotFactor h
  set α₁ := alphaMap u (gh * fh)
  set α₂ := alphaMap u fh
  set β := mulOnRange u hgh

  have hFα₁ : FiniteDimensional K (LinearMap.range α₁) :=
    finiteDimensional_range_alphaMap u (gh * fh)
  have hFα₂ : FiniteDimensional K (LinearMap.range α₂) :=
    finiteDimensional_range_alphaMap u fh
  have hFS₁ : FiniteDimensional K (LinearMap.range (α₁ ∘ₗ dQ)) := by
    apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range α₁)
    exact LinearMap.range_comp_le_range _ _
  have hFS₂ : FiniteDimensional K (LinearMap.range (α₂ ∘ₗ (β ∘ₗ dQ))) := by
    apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range α₂)
    exact LinearMap.range_comp_le_range _ _

  have hFT₂' : FiniteDimensional K (LinearMap.range ((β ∘ₗ dQ) ∘ₗ α₂)) :=
    instFinDimRangeMulDeltaAlpha u h fh hgh

  have hcyc₁ : finrankTrace (dQ ∘ₗ α₁) = finrankTrace (α₁ ∘ₗ dQ) :=
    finrankTrace_comp_comm α₁ dQ
  have hcyc₂ : finrankTrace ((β ∘ₗ dQ) ∘ₗ α₂) = finrankTrace (α₂ ∘ₗ (β ∘ₗ dQ)) :=
    finrankTrace_comp_comm α₂ (β ∘ₗ dQ)

  have hSeq : α₁ ∘ₗ dQ = α₂ ∘ₗ (β ∘ₗ dQ) := by
    apply LinearMap.ext; intro y
    simp only [LinearMap.comp_apply]
    rw [alphaMap_apply, alphaMap_apply, mulOnRange_apply]
    congr 1
    ring

  show finrankTrace (dQ ∘ₗ α₁) = finrankTrace ((β ∘ₗ dQ) ∘ₗ α₂)
  rw [hcyc₁, hcyc₂]
  exact finrankTrace_congr hSeq

end Cyclicity
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section Headline

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [∀ u : Place K L, u.FiniteResidue]

attribute [local instance] FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue.instFinDimRangeSub
open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (alphaMap finrankTrace_congr finrankTrace_sub)
theorem tateResidue_projectorIndep : TateResidueProjectorIndependence K L := by
  intro u pA' h fh gh hgh _ _

  set Φ := tateCommRestrict (tateProj u) (completionMulLeft u fh) (completionMulLeft u gh)
  set Ψ' := tateCommRestrict pA' (completionMulLeft u fh) (completionMulLeft u gh)

  let e : LinearMap.range pA' ≃ₗ[K] LinearMap.range (tateProj u) :=
    LinearEquiv.ofEq _ _ h.range_eq.symm
  set Ψ := e.conj Ψ' with hΨdef

  have hFΨ : FiniteDimensional K (LinearMap.range Ψ) := by
    rw [hΨdef, range_conj_eq_map]
    infer_instance

  have hΨeq : finrankTrace Ψ = finrankTrace Ψ' := finrankTrace_conj e Ψ'
  show finrankTrace Φ = finrankTrace Ψ'
  rw [← hΨeq]

  set dQ := deltaQuotFactor h
  set T₁ := dQ ∘ₗ alphaMap u (gh * fh) with hT₁def
  set T₂ := mulOnRange u hgh ∘ₗ dQ ∘ₗ alphaMap u fh with hT₂def

  have hΦΨ : Φ - Ψ = T₁ - T₂ := by
    apply LinearMap.ext; intro a
    apply Subtype.ext

    simp only [LinearMap.sub_apply, AddSubgroupClass.coe_sub]

    have hΦv : (Φ a : u.adicCompletion)
        = (tateCommRestrict (tateProj u) (completionMulLeft u fh) (completionMulLeft u gh) a : u.adicCompletion) :=
      rfl
    have hΨv : (Ψ a : u.adicCompletion) = tateComm pA' (completionMulLeft u fh) (completionMulLeft u gh)
        (a : u.adicCompletion) := by
      show ((e.conj Ψ') a : u.adicCompletion) = _
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]

      have he_coe : ∀ (x : LinearMap.range pA'), ((e x : LinearMap.range (tateProj u)) :
          u.adicCompletion) = (x : u.adicCompletion) := fun x => rfl
      have hesymm_coe : ∀ (x : LinearMap.range (tateProj u)),
          ((e.symm x : LinearMap.range pA') : u.adicCompletion)
          = (x : u.adicCompletion) := fun x => rfl
      rw [he_coe, tateCommRestrict_apply, hesymm_coe]
    rw [hΦv, hΨv]

    rw [tateCommRestrict_diff u pA' h hgh fh a]

    have hT₁v : (T₁ a : u.adicCompletion)
        = (tateProj u - pA') (gh * fh * (a : u.adicCompletion)) := by
      simp only [T₁, LinearMap.comp_apply, dQ]
      rw [alphaMap_apply, deltaQuotFactor_apply]
    have hT₂v : (T₂ a : u.adicCompletion)
        = gh * (tateProj u - pA') (fh * (a : u.adicCompletion)) := by
      simp only [T₂, LinearMap.comp_apply, dQ]
      rw [alphaMap_apply, mulOnRange_apply, deltaQuotFactor_apply]
    rw [hT₁v, hT₂v]

  have hFT₁ : FiniteDimensional K (LinearMap.range T₁) :=
    instFinDimRangeDeltaAlpha u h (gh * fh)
  have hFT₂ : FiniteDimensional K (LinearMap.range T₂) :=
    instFinDimRangeMulDeltaAlpha u h fh hgh

  have hchain : finrankTrace Φ - finrankTrace Ψ = finrankTrace T₁ - finrankTrace T₂ := by
    rw [finrankTrace_sub Φ Ψ, finrankTrace_sub T₁ T₂]
    exact finrankTrace_congr hΦΨ
  rw [← sub_eq_zero, hchain, finrankTrace_term_eq u h fh hgh, sub_self]

end Headline
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end ModularCurve.TateResidue
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section
section

set_option maxHeartbeats 12800000
set_option synthInstance.maxHeartbeats 6400000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

p2m_open "AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place LinearMap FermatProofs.TateResidueTraceCompatibility.LinearMap Submodule FermatProofs.TateResidueTraceCompatibility.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "finrankTrace tateComm tateComm_apply tateCommRestrict tateCommRestrict_apply tateCommTrace tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft tateRes TateCommutatorFinite TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

section Additivity

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

attribute [local instance] FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue.instFinDimRangeNeg

scoped instance instFinDimRangeZero : FiniteDimensional K (LinearMap.range (0 : V →ₗ[K] V)) := by
  rw [LinearMap.range_zero]; infer_instance

theorem finrankTrace_zero : finrankTrace (0 : V →ₗ[K] V) = 0 := by
  unfold finrankTrace
  have hrest : (0 : V →ₗ[K] V).restrict
      (p := LinearMap.range (0 : V →ₗ[K] V))
      (fun x _ => LinearMap.mem_range_self _ x) = 0 := by
    apply LinearMap.ext; intro; apply Subtype.ext; rfl
  rw [hrest, _root_.map_zero]

attribute [local instance] FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue.instFinDimRangeAdd

end Additivity
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end ModularCurve.TateResidue
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section
section

set_option maxHeartbeats 12800000
set_option synthInstance.maxHeartbeats 6400000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

p2m_open "AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place LinearMap FermatProofs.TateResidueTraceCompatibility.LinearMap Submodule FermatProofs.TateResidueTraceCompatibility.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "finrankTrace tateComm tateComm_apply tateCommRestrict tateCommRestrict_apply tateCommTrace tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft tateRes TateCommutatorFinite TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

section DualAmbient

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def tateCommDual (pA φ ψ : V →ₗ[K] V) : V →ₗ[K] V :=
  φ ∘ₗ pA ∘ₗ ψ ∘ₗ pA - ψ ∘ₗ pA ∘ₗ φ ∘ₗ pA

theorem tateCommDual_apply (pA φ ψ : V →ₗ[K] V) (x : V) :
    tateCommDual pA φ ψ x = φ (pA (ψ (pA x))) - ψ (pA (φ (pA x))) := rfl

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (finrankTrace_comp_comm finrankTrace_congr)
theorem tateCommTrace_eq_finrankTrace_tateCommDual {pA φ ψ : V →ₗ[K] V}
    [hR : FiniteDimensional K (LinearMap.range (tateCommRestrict pA φ ψ))]
    [hD : FiniteDimensional K (LinearMap.range (tateCommDual pA φ ψ))] :
    tateCommTrace pA φ ψ = finrankTrace (tateCommDual pA φ ψ) := by

  set r : V →ₗ[K] LinearMap.range pA :=
    pA.codRestrict (LinearMap.range pA) (fun x => LinearMap.mem_range_self pA x) with hr
  set incl : LinearMap.range pA →ₗ[K] V := (LinearMap.range pA).subtype with hincl

  set X : V →ₗ[K] V := φ ∘ₗ pA ∘ₗ ψ - ψ ∘ₗ pA ∘ₗ φ with hX

  have hinclr : incl ∘ₗ r = pA := by
    apply LinearMap.ext; intro x; rfl
  have htateCommDual : X ∘ₗ pA = tateCommDual pA φ ψ := by
    apply LinearMap.ext; intro x
    simp only [hX, LinearMap.comp_apply, LinearMap.sub_apply, tateCommDual_apply]
  have htateCommRestrict : r ∘ₗ X ∘ₗ incl = tateCommRestrict pA φ ψ := by
    apply LinearMap.ext; intro a; apply Subtype.ext
    show pA (X (a : V)) = (tateCommRestrict pA φ ψ a : V)
    rw [tateCommRestrict_apply, tateComm_apply]
    simp only [hX, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]

  have heqXir : (X ∘ₗ incl) ∘ₗ r = tateCommDual pA φ ψ := by
    rw [LinearMap.comp_assoc, hinclr, htateCommDual]
  have hRfg : FiniteDimensional K (LinearMap.range (r ∘ₗ (X ∘ₗ incl))) :=
    htateCommRestrict.symm ▸ hR
  have hRgf : FiniteDimensional K (LinearMap.range ((X ∘ₗ incl) ∘ₗ r)) :=
    heqXir.symm ▸ hD
  calc tateCommTrace pA φ ψ
      = finrankTrace (tateCommRestrict pA φ ψ) := rfl
    _ = finrankTrace (r ∘ₗ (X ∘ₗ incl)) := (finrankTrace_congr htateCommRestrict).symm
    _ = finrankTrace ((X ∘ₗ incl) ∘ₗ r) := finrankTrace_comp_comm (X ∘ₗ incl) r
    _ = finrankTrace (tateCommDual pA φ ψ) := finrankTrace_congr heqXir

end DualAmbient
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section FinsetAdditivity

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

attribute [local instance] FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue.instFinDimRangeAdd
open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (instFinDimRangeAdd)
scoped instance instFinDimRangeSum {ι : Type*} (s : Finset ι) (f : ι → V →ₗ[K] V)
    [∀ i, FiniteDimensional K (LinearMap.range (f i))] :
    FiniteDimensional K (LinearMap.range (∑ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact instFinDimRangeZero
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact instFinDimRangeAdd _ _

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (finrankTrace_add finrankTrace_congr)
theorem finrankTrace_sum {ι : Type*} (s : Finset ι) (f : ι → V →ₗ[K] V)
    [∀ i, FiniteDimensional K (LinearMap.range (f i))] :
    finrankTrace (∑ i ∈ s, f i) = ∑ i ∈ s, finrankTrace (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    calc finrankTrace (∑ i ∈ (∅ : Finset ι), f i)
        = finrankTrace (0 : V →ₗ[K] V) := finrankTrace_congr Finset.sum_empty
      _ = 0 := finrankTrace_zero
      _ = ∑ i ∈ (∅ : Finset ι), finrankTrace (f i) := Finset.sum_empty.symm
  | insert a s ha ih =>
    have := instFinDimRangeSum s f
    have hRHS : (∑ i ∈ insert a s, finrankTrace (f i) : K)
        = finrankTrace (f a) + ∑ i ∈ s, finrankTrace (f i) := Finset.sum_insert ha
    rw [hRHS, ← ih]
    calc finrankTrace (∑ i ∈ insert a s, f i)
        = finrankTrace (f a + ∑ i ∈ s, f i) := finrankTrace_congr (Finset.sum_insert ha)
      _ = finrankTrace (f a) + finrankTrace (∑ i ∈ s, f i) := finrankTrace_add _ _

end FinsetAdditivity
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section LemmaC

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem finiteDimensional_range_comp_middle
    {M₁ M₂ M₃ M₄ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [AddCommGroup M₄] [Module K M₁] [Module K M₂] [Module K M₃] [Module K M₄]
    (A : M₃ →ₗ[K] M₄) (δ : M₂ →ₗ[K] M₃) (B : M₁ →ₗ[K] M₂)
    [FiniteDimensional K (LinearMap.range δ)] :
    FiniteDimensional K (LinearMap.range (A ∘ₗ δ ∘ₗ B)) := by
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.map A (LinearMap.range δ))
  rintro x ⟨y, rfl⟩
  exact ⟨δ (B y), LinearMap.mem_range_self _ _, rfl⟩

end LemmaC
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section AmbientFinite

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)
variable [u.FiniteResidue]

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (alphaMap finiteDimensional_range_alphaMap tateProj_mem_integers tateProj_of_mem)
theorem finiteDimensional_range_tateCommDual_tateProj
    (fh : u.adicCompletion) {gh : u.adicCompletion} (hgh : gh ∈ u.adicCompletionIntegers) :
    FiniteDimensional K
      (LinearMap.range (tateCommDual (tateProj u) (completionMulLeft u fh) (completionMulLeft u gh))) := by

  have hker : LinearMap.range (tateProj u)
      ≤ LinearMap.ker (LinearMap.id - tateProj u) := by
    rintro x ⟨y, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      tateProj_of_mem u (tateProj_mem_integers u y), sub_self]

  set pre : u.adicCompletion →ₗ[K] LinearMap.range (tateProj u) :=
    (tateProj u).codRestrict (LinearMap.range (tateProj u))
      (fun x => LinearMap.mem_range_self _ x) with hpre
  set post : (u.adicCompletion ⧸ LinearMap.range (tateProj u)) →ₗ[K] u.adicCompletion :=
    (completionMulLeft u gh) ∘ₗ Submodule.liftQ _ (LinearMap.id - tateProj u) hker with hpost

  have hfactor : tateCommDual (tateProj u) (completionMulLeft u fh) (completionMulLeft u gh)
      = post ∘ₗ alphaMap u fh ∘ₗ pre := by
    apply LinearMap.ext; intro x

    change fh * tateProj u (gh * tateProj u x) - gh * tateProj u (fh * tateProj u x)
      = gh * (fh * tateProj u x - tateProj u (fh * tateProj u x))
    rw [tateProj_of_mem u (mul_mem hgh (tateProj_mem_integers u x))]
    ring
  rw [hfactor]
  have := finiteDimensional_range_alphaMap u fh
  exact finiteDimensional_range_comp_middle post (alphaMap u fh) pre

end AmbientFinite
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section TateResSum

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

attribute [local instance] FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue.instFinDimRangeAdd
open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (finrankTrace_congr tateRes_add_fst)
theorem tateRes_sum_fst {ι : Type*} (s : Finset ι) (f : ι → u.adicCompletion)
    (gh : u.adicCompletion) (hfin : TateCommutatorFinite K L) :
    haveI := fun i => hfin u (f i) gh
    haveI := hfin u (∑ i ∈ s, f i) gh
    ∑ i ∈ s, tateRes u (f i) gh = tateRes u (∑ i ∈ s, f i) gh := by
  have := fun i => hfin u (f i) gh
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := hfin u (0 : u.adicCompletion) gh
    rw [Finset.sum_empty, Finset.sum_empty]

    unfold tateRes tateCommTrace
    have h0 : tateCommRestrict (tateProj u) (completionMulLeft u 0) (completionMulLeft u gh) = 0 := by
      apply LinearMap.ext; intro a; apply Subtype.ext
      rw [tateCommRestrict_apply, tateComm_apply]
      simp [completionMulLeft]
    rw [finrankTrace_congr h0, finrankTrace_zero]
  | insert a s ha ih =>
    have := hfin u (∑ i ∈ s, f i) gh
    have := hfin u (∑ i ∈ insert a s, f i) gh
    have := hfin u (f a + ∑ i ∈ s, f i) gh
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih,
      tateRes_add_fst u (f a) (∑ i ∈ s, f i) gh]

end TateResSum
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section BlockSum₂

variable (K F : Type*) [Field K] [Field F] [Algebra K F]
variable (E : Type*) [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]

def TateTraceCompatibleBlockSum (hfinF : TateCommutatorFinite K F)
    (hfinE : TateCommutatorFinite K E) : Prop :=
  ∀ [HasPrincipalDivisors K E] [HasPrincipalDivisors K F] [FiniteDimensional E F]
    (v : Place K E) (w : Place K F) (hw : w ∈ v.fiber F) (g : F),
    haveI := hfinF w (algebraMap F w.adicCompletion g)
      (algebraMap F w.adicCompletion (algebraMap E F v.uniformizer))
    let b := Module.finBasis (w.restrict E).adicCompletion w.adicCompletion
    let M := LinearMap.toMatrix b b
      (Algebra.lmul (w.restrict E).adicCompletion w.adicCompletion
        (algebraMap F w.adicCompletion g))
    haveI := fun i => hfinE (w.restrict E) (M i i)
      (algebraMap E (w.restrict E).adicCompletion (w.restrict E).uniformizer)
    tateRes w (algebraMap F w.adicCompletion g)
        (algebraMap F w.adicCompletion (algebraMap E F v.uniformizer))
      = ∑ i, tateRes (w.restrict E) (M i i)
          (algebraMap E (w.restrict E).adicCompletion (w.restrict E).uniformizer)

end BlockSum₂
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section Headline

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]
variable [HasCanonicalLocalResidueKStar K F] [HasCanonicalLocalResidueKStar K E]

theorem tateResidueTraceCompatible_of_blockSum
    (hfinF : TateCommutatorFinite K F) (hfinE : TateCommutatorFinite K E)
    (hBS : TateTraceCompatibleBlockSum K F E hfinF hfinE) :
    TateResidueTraceCompatible K F E hfinF hfinE := by
  intro _ _ _ v w hw g

  have hv : w.restrict E = v := Place.mem_fiber.mp hw
  subst hv

  set V₀ := (w.restrict E).adicCompletion
  set W₀ := w.adicCompletion
  set b : Module.Basis (Fin (Module.finrank V₀ W₀)) V₀ W₀ := Module.finBasis V₀ W₀ with hb
  set M := LinearMap.toMatrix b b (Algebra.lmul V₀ W₀ (algebraMap F W₀ g)) with hM
  set πv := algebraMap E V₀ (w.restrict E).uniformizer

  have hfiw := hfinF w (algebraMap F W₀ g)
    (algebraMap F W₀ (algebraMap E F (w.restrict E).uniformizer))
  have hfiv := fun i => hfinE (w.restrict E) (M i i) πv
  have hfisum := hfinE (w.restrict E) (∑ i, M i i) πv

  have hBSw := hBS (w.restrict E) w hw g
  simp only at hBSw
  rw [hBSw]

  rw [tateRes_sum_fst (w.restrict E) Finset.univ (fun i => M i i) πv hfinE]

  have hdiag : ∑ i, M i i = Algebra.trace V₀ W₀ (algebraMap F W₀ g) := by
    have htr := LinearMap.trace_eq_matrix_trace (R := V₀) b
      (Algebra.lmul V₀ W₀ (algebraMap F W₀ g))
    rw [show (Algebra.trace V₀ W₀ (algebraMap F W₀ g) : V₀)
      = LinearMap.trace V₀ W₀ (Algebra.lmul V₀ W₀ (algebraMap F W₀ g)) from rfl, htr,
      hM, Matrix.trace]
    rfl

  have hcast : completionTraceAtPlace (w.restrict E) w hw g
      = placeCompletionTraceOnField E w g := rfl
  have hτ : ∑ i, M i i = completionTraceAtPlace (w.restrict E) w hw g := by
    rw [hcast, completionTrace_extension_apply, hdiag]
  rw [show (∑ i ∈ Finset.univ, M i i) = ∑ i, M i i from rfl, hτ]

end Headline
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end ModularCurve.TateResidue
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section
section

set_option maxHeartbeats 25600000
set_option synthInstance.maxHeartbeats 6400000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

p2m_open "AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place LinearMap FermatProofs.TateResidueTraceCompatibility.LinearMap Submodule FermatProofs.TateResidueTraceCompatibility.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "finrankTrace tateComm tateComm_apply tateCommRestrict tateCommRestrict_apply tateCommTrace tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft tateRes TateCommutatorFinite TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

section ConjNaturality

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
variable [AddCommGroup N] [Module K N]

theorem tateCommDual_conj (e : M ≃ₗ[K] N) (pA φ ψ : M →ₗ[K] M) :
    e.conj (tateCommDual pA φ ψ) = tateCommDual (e.conj pA) (e.conj φ) (e.conj ψ) := by
  apply LinearMap.ext; intro x
  simp only [LinearEquiv.conj_apply, tateCommDual_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, map_sub, LinearEquiv.symm_apply_apply]

end ConjNaturality
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section ProdProj

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (v : Place K L)

def prodTateProj (ι : Type*) :
    (ι → v.adicCompletion) →ₗ[K] (ι → v.adicCompletion) :=
  LinearMap.pi (fun i => tateProj v ∘ₗ LinearMap.proj i)

theorem prodTateProj_apply {ι : Type*} (x : ι → v.adicCompletion) (i : ι) :
    prodTateProj v ι x i = tateProj v (x i) := rfl

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (tateProj_idem)
theorem prodTateProj_idem {ι : Type*} (x : ι → v.adicCompletion) :
    prodTateProj v ι (prodTateProj v ι x) = prodTateProj v ι x :=
  funext fun i => congrFun (congrArg DFunLike.coe (tateProj_idem v)) (x i)

end ProdProj
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section BlockDecomp

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (v : Place K L)
variable {n : ℕ}

def matMulLin (M : Matrix (Fin n) (Fin n) v.adicCompletion) :
    (Fin n → v.adicCompletion) →ₗ[K] (Fin n → v.adicCompletion) :=
  LinearMap.pi (fun i => ∑ j, completionMulLeft v (M i j) ∘ₗ LinearMap.proj j)

theorem matMulLin_apply (M : Matrix (Fin n) (Fin n) v.adicCompletion)
    (x : Fin n → v.adicCompletion) (i : Fin n) :
    matMulLin v M x i = ∑ j, M i j * x j := by
  simp only [matMulLin, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  rfl

def scalarLin (πv : v.adicCompletion) :
    (Fin n → v.adicCompletion) →ₗ[K] (Fin n → v.adicCompletion) :=
  LinearMap.pi (fun i => completionMulLeft v πv ∘ₗ LinearMap.proj i)

theorem scalarLin_apply (πv : v.adicCompletion) (x : Fin n → v.adicCompletion) (i : Fin n) :
    scalarLin v πv x i = πv * x i := rfl

theorem tateCommDual_prodTateProj_eq_blockSum
    (M : Matrix (Fin n) (Fin n) v.adicCompletion) (πv : v.adicCompletion) :
    tateCommDual (prodTateProj v (Fin n)) (matMulLin v M) (scalarLin v πv)
      = ∑ i, ∑ j, LinearMap.single K (fun _ => v.adicCompletion) i
          ∘ₗ tateCommDual (tateProj v) (completionMulLeft v (M i j)) (completionMulLeft v πv)
          ∘ₗ LinearMap.proj j := by
  apply LinearMap.ext; intro x; funext i

  have hRHS : ((∑ i', ∑ j, LinearMap.single K (fun _ => v.adicCompletion) i'
          ∘ₗ tateCommDual (tateProj v) (completionMulLeft v (M i' j)) (completionMulLeft v πv)
          ∘ₗ LinearMap.proj j) x) i
      = ∑ j, tateCommDual (tateProj v) (completionMulLeft v (M i j)) (completionMulLeft v πv) (x j) := by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Finset.sum_apply, LinearMap.single_apply]
    rw [Finset.sum_eq_single i (fun i' _ hi' => ?_) (fun h => absurd (Finset.mem_univ i) h)]
    · simp only [Pi.single_eq_same]
    · exact Finset.sum_eq_zero fun j _ => Pi.single_eq_of_ne' hi' _
  rw [hRHS, tateCommDual_apply]

  simp only [prodTateProj_apply, matMulLin_apply, scalarLin_apply, Pi.sub_apply]
  rw [show tateProj v (∑ j, M i j * tateProj v (x j))
      = ∑ j, tateProj v (M i j * tateProj v (x j)) from map_sum _ _ _,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tateCommDual_apply]; rfl

end BlockDecomp
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section BlockTrace

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {n : ℕ}

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (finrankTrace_comp_comm finrankTrace_congr)
theorem finrankTrace_blockSum (T : Fin n → Fin n → (V →ₗ[K] V))
    [hT : ∀ i j, FiniteDimensional K (LinearMap.range (T i j))] :
    haveI : ∀ (i j : Fin n), FiniteDimensional K (LinearMap.range
        (LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i j
          ∘ₗ (LinearMap.proj j : (Fin n → V) →ₗ[K] V))) :=
      fun i j => finiteDimensional_range_comp_middle
        (LinearMap.single K (fun _ : Fin n => V) i) (T i j)
        (LinearMap.proj j : (Fin n → V) →ₗ[K] V)
    finrankTrace (∑ i, ∑ j, LinearMap.single K (fun _ : Fin n => V) i
        ∘ₗ T i j ∘ₗ (LinearMap.proj j : (Fin n → V) →ₗ[K] V))
      = ∑ i, finrankTrace (T i i) := by
  have : ∀ (i j : Fin n), FiniteDimensional K (LinearMap.range
      (LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i j
        ∘ₗ (LinearMap.proj j : (Fin n → V) →ₗ[K] V))) :=
    fun i j => finiteDimensional_range_comp_middle
      (LinearMap.single K (fun _ : Fin n => V) i) (T i j)
      (LinearMap.proj j : (Fin n → V) →ₗ[K] V)
  have : ∀ (i : Fin n), FiniteDimensional K (LinearMap.range
      (∑ j, LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i j
        ∘ₗ (LinearMap.proj j : (Fin n → V) →ₗ[K] V))) :=
    fun i => instFinDimRangeSum _ _
  rw [finrankTrace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finrankTrace_sum]

  have hassoc : ∀ (j : Fin n), LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i j
      ∘ₗ (LinearMap.proj j : (Fin n → V) →ₗ[K] V)
      = (LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i j)
        ∘ₗ (LinearMap.proj j : (Fin n → V) →ₗ[K] V) := fun j => rfl
  have hswap : ∀ (j : Fin n), (LinearMap.proj j : (Fin n → V) →ₗ[K] V)
      ∘ₗ (LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i j)
      = if j = i then T i i else 0 := fun j => by
    apply LinearMap.ext; intro y
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply]
    by_cases hji : j = i
    · subst hji; rw [ite_eq_left rfl, Pi.single_eq_same]
    · rw [ite_eq_right hji, Pi.single_eq_of_ne hji, LinearMap.zero_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i) h)]
  ·
    have hfi : FiniteDimensional K (LinearMap.range
        ((LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i i)
          ∘ₗ (LinearMap.proj i : (Fin n → V) →ₗ[K] V))) := hassoc i ▸ inferInstance
    have hgi : FiniteDimensional K (LinearMap.range
        ((LinearMap.proj i : (Fin n → V) →ₗ[K] V)
          ∘ₗ (LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i i))) := by
      rw [hswap i, ite_eq_left rfl]; exact hT i i
    calc finrankTrace (LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i i
            ∘ₗ (LinearMap.proj i : (Fin n → V) →ₗ[K] V))
        = finrankTrace ((LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i i)
            ∘ₗ (LinearMap.proj i : (Fin n → V) →ₗ[K] V)) := finrankTrace_congr (hassoc i)
      _ = finrankTrace ((LinearMap.proj i : (Fin n → V) →ₗ[K] V)
            ∘ₗ (LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i i)) :=
          finrankTrace_comp_comm _ _
      _ = finrankTrace (T i i) := finrankTrace_congr (by rw [hswap i, ite_eq_left rfl])
  ·
    have hfj : FiniteDimensional K (LinearMap.range
        ((LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i j)
          ∘ₗ (LinearMap.proj j : (Fin n → V) →ₗ[K] V))) := hassoc j ▸ inferInstance
    have hgj : FiniteDimensional K (LinearMap.range
        ((LinearMap.proj j : (Fin n → V) →ₗ[K] V)
          ∘ₗ (LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i j))) := by
      rw [hswap j, ite_eq_right hj]; exact instFinDimRangeZero
    calc finrankTrace (LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i j
            ∘ₗ (LinearMap.proj j : (Fin n → V) →ₗ[K] V))
        = finrankTrace ((LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i j)
            ∘ₗ (LinearMap.proj j : (Fin n → V) →ₗ[K] V)) := finrankTrace_congr (hassoc j)
      _ = finrankTrace ((LinearMap.proj j : (Fin n → V) →ₗ[K] V)
            ∘ₗ (LinearMap.single K (fun _ : Fin n => V) i ∘ₗ T i j)) :=
          finrankTrace_comp_comm _ _
      _ = finrankTrace (0 : V →ₗ[K] V) := finrankTrace_congr (by rw [hswap j, ite_eq_right hj])
      _ = 0 := finrankTrace_zero

end BlockTrace
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section Headline

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]

scoped instance instIsScalarTowerRestrictAdicCompletion (w : Place K F) :
    IsScalarTower K (w.restrict E).adicCompletion w.adicCompletion :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K F w.adicCompletion c,
      IsScalarTower.algebraMap_apply K E F c,
      IsScalarTower.algebraMap_apply K E (w.restrict E).adicCompletion c]
    exact placeCompletionComap_algebraMap_algebraMap E w (algebraMap K E c)

end Headline
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end ModularCurve.TateResidue
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section
section

set_option maxHeartbeats 51200000
set_option synthInstance.maxHeartbeats 6400000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

p2m_open "AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place LinearMap FermatProofs.TateResidueTraceCompatibility.LinearMap Submodule FermatProofs.TateResidueTraceCompatibility.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "finrankTrace tateComm tateComm_apply tateCommRestrict tateCommRestrict_apply tateCommTrace tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft tateRes TateCommutatorFinite TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

section Freeness

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]

attribute [local instance] FermatProofs.S_AlgebraicCurve_tateChainRule.instAlgebraSubtypeMemValuationSubring_fLT
theorem free_adicCompletionIntegers (w : Place K F) [FiniteDimensional E F]
    [Algebra.IsSeparable (w.restrict E).adicCompletion w.adicCompletion] :
    Module.Free (w.restrict E).adicCompletionIntegers w.adicCompletionIntegers := by
  have : Algebra.IsAlgebraic (w.restrict E).adicCompletion w.adicCompletion :=
    Algebra.IsAlgebraic.of_finite _ _
  have : IsIntegralClosure w.adicCompletionIntegers (w.restrict E).adicCompletionIntegers
      w.adicCompletion := isIntegralClosure_adicCompletionIntegers E w
  have : IsNoetherian (w.restrict E).adicCompletionIntegers w.adicCompletionIntegers :=
    IsIntegralClosure.isNoetherian (w.restrict E).adicCompletionIntegers
      (w.restrict E).adicCompletion w.adicCompletion w.adicCompletionIntegers
  have : Module.Finite (w.restrict E).adicCompletionIntegers w.adicCompletionIntegers :=
    Module.IsNoetherian.finite _ _
  exact Module.free_of_finite_type_torsion_free'

end Freeness
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section IntegralBasis₂

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]

structure IntegralBasisData (w : Place K F) [FiniteDimensional E F] where

  basis : Module.Basis
    (Fin (Module.finrank (w.restrict E).adicCompletion w.adicCompletion))
    (w.restrict E).adicCompletion w.adicCompletion

  basis_mem : ∀ i, basis i ∈ w.adicCompletionIntegers

  mem_integers_iff : ∀ y, y ∈ w.adicCompletionIntegers
    ↔ ∀ i, basis.repr y i ∈ (w.restrict E).adicCompletionIntegers

variable (K F E) in

def TateIntegralBasisCompatible : Prop :=
  ∀ [HasPrincipalDivisors K E] [HasPrincipalDivisors K F] [FiniteDimensional E F]
    (w : Place K F), Nonempty (IntegralBasisData (E := E) w)

end IntegralBasis₂
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section IntegralProdProj

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]
variable (w : Place K F) [FiniteDimensional E F] (D : IntegralBasisData (E := E) w)

def integralBasisEquivFunK : w.adicCompletion ≃ₗ[K]
    (Fin (Module.finrank (w.restrict E).adicCompletion w.adicCompletion)
      → (w.restrict E).adicCompletion) :=
  D.basis.equivFun.restrictScalars K

theorem integralBasisEquivFunK_apply (y : w.adicCompletion) :
    integralBasisEquivFunK w D y = D.basis.equivFun y := rfl

def integralProdProj : w.adicCompletion →ₗ[K] w.adicCompletion :=
  (integralBasisEquivFunK w D).symm.conj (prodTateProj (w.restrict E) _)

theorem integralProdProj_idem (y : w.adicCompletion) :
    integralProdProj w D (integralProdProj w D y) = integralProdProj w D y := by
  unfold integralProdProj
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  rw [prodTateProj_idem]

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (mem_adicIntegersKSubmod_iff tateProj_mem_integers tateProj_of_mem)
theorem range_integralProdProj :
    LinearMap.range (integralProdProj w D) = adicIntegersKSubmod w := by
  apply le_antisymm
  · rintro y ⟨z, rfl⟩

    rw [mem_adicIntegersKSubmod_iff, D.mem_integers_iff]
    intro i
    have : D.basis.repr (integralProdProj w D z) i
        = tateProj (w.restrict E) ((D.basis.equivFun z) i) := by
      have hipp : integralProdProj w D z
          = D.basis.equivFun.symm (prodTateProj (w.restrict E) _ (D.basis.equivFun z)) := by
        unfold integralProdProj
        simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.symm_symm, integralBasisEquivFunK, LinearEquiv.restrictScalars_apply,
          LinearEquiv.restrictScalars_symm_apply]
      rw [hipp, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply,
        prodTateProj_apply]
    rw [this]
    exact tateProj_mem_integers (w.restrict E) _
  · intro y hy
    refine ⟨y, ?_⟩

    have hrepr := (D.mem_integers_iff y).mp ((mem_adicIntegersKSubmod_iff w y).mp hy)
    unfold integralProdProj
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_symm]
    rw [show prodTateProj (w.restrict E) _ ((integralBasisEquivFunK w D) y)
      = (integralBasisEquivFunK w D) y from ?_]
    · exact (integralBasisEquivFunK w D).symm_apply_apply y
    · funext i
      rw [prodTateProj_apply, integralBasisEquivFunK_apply, Module.Basis.equivFun_apply]
      exact tateProj_of_mem (w.restrict E) (hrepr i)

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (range_tateProj tateProj_idem)
theorem sameRangeProjectors_integralProdProj :
    SameRangeProjectors (tateProj w) (integralProdProj w D) where
  projector_idem x := congrFun (congrArg DFunLike.coe (tateProj_idem w)) x
  idem_pA' := integralProdProj_idem w D
  range_eq := (range_tateProj w).trans (range_integralProdProj w D).symm

end IntegralProdProj
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section Headline

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]

theorem integralBasisEquivFunK_conj_lmulK_algebraMap (w : Place K F) [FiniteDimensional E F]
    (D : IntegralBasisData (E := E) w) (g : F) :
    (integralBasisEquivFunK w D).conj (completionMulLeft w (algebraMap F w.adicCompletion g))
      = matMulLin (w.restrict E)
          (LinearMap.toMatrix D.basis D.basis
            (Algebra.lmul (w.restrict E).adicCompletion w.adicCompletion
              (algebraMap F w.adicCompletion g))) := by
  apply LinearMap.ext; intro x; funext i
  rw [matMulLin_apply, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe]
  show D.basis.equivFun (algebraMap F w.adicCompletion g * (D.basis.equivFun.symm x)) i
    = ∑ j, (LinearMap.toMatrix D.basis D.basis
        (Algebra.lmul (w.restrict E).adicCompletion w.adicCompletion
          (algebraMap F w.adicCompletion g))) i j * x j
  have hreprsymm : ⇑(D.basis.repr (D.basis.equivFun.symm x)) = x := by
    funext j; rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  rw [Module.Basis.equivFun_apply,
    show algebraMap F w.adicCompletion g * D.basis.equivFun.symm x
    = Algebra.lmul (w.restrict E).adicCompletion w.adicCompletion
        (algebraMap F w.adicCompletion g) (D.basis.equivFun.symm x) from rfl,
    ← LinearMap.toMatrix_mulVec_repr D.basis D.basis, hreprsymm, Matrix.mulVec]
  rfl

theorem integralBasisEquivFunK_conj_lmulK_scalar (w : Place K F) [FiniteDimensional E F]
    (D : IntegralBasisData (E := E) w) (e : E) :
    (integralBasisEquivFunK w D).conj
        (completionMulLeft w (algebraMap F w.adicCompletion (algebraMap E F e)))
      = scalarLin (w.restrict E) (algebraMap E (w.restrict E).adicCompletion e) := by
  apply LinearMap.ext; intro x; funext i
  rw [scalarLin_apply, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe]
  show D.basis.equivFun (algebraMap F w.adicCompletion (algebraMap E F e)
      * (D.basis.equivFun.symm x)) i
    = algebraMap E (w.restrict E).adicCompletion e * x i
  have halg : algebraMap F w.adicCompletion (algebraMap E F e)
      = algebraMap (w.restrict E).adicCompletion w.adicCompletion
          (algebraMap E (w.restrict E).adicCompletion e) :=
    placeCompletionComap_algebraMap_algebraMap E w e
  rw [halg, ← Algebra.smul_def, map_smul, LinearEquiv.apply_symm_apply,
    Pi.smul_apply, smul_eq_mul]

open FermatProofs.S_AlgebraicCurve_tateChainRule.ModularCurve.TateResidue (finrankTrace_congr)
theorem tateTraceCompatibleBlockSum_of_integralBasis
    [∀ w : Place K F, w.FiniteResidue] [∀ v : Place K E, v.FiniteResidue]
    (hfinF : TateCommutatorFinite K F) (hfinE : TateCommutatorFinite K E)
    (hIBC : TateIntegralBasisCompatible K F E) :
    TateTraceCompatibleBlockSum K F E hfinF hfinE := by
  intro _ _ _ v w hw g
  have hv : w.restrict E = v := Place.mem_fiber.mp hw
  subst hv
  obtain ⟨D⟩ := hIBC w
  set V₀ := (w.restrict E).adicCompletion
  set W₀ := w.adicCompletion
  set n := Module.finrank V₀ W₀
  set b : Module.Basis (Fin n) V₀ W₀ := Module.finBasis V₀ W₀ with hb
  set M := LinearMap.toMatrix b b (Algebra.lmul V₀ W₀ (algebraMap F W₀ g)) with hM
  set M' := LinearMap.toMatrix D.basis D.basis
    (Algebra.lmul V₀ W₀ (algebraMap F W₀ g)) with hM'
  set πv := algebraMap E V₀ (w.restrict E).uniformizer with hπv
  set ghF := algebraMap F W₀ (algebraMap E F (w.restrict E).uniformizer) with hghF
  set eD : W₀ ≃ₗ[K] (Fin n → V₀) := integralBasisEquivFunK w D with heD
  set P := prodTateProj (w.restrict E) (Fin n) with hP
  set pI := integralProdProj w D with hpI

  have hghmem : ghF ∈ w.adicCompletionIntegers := by
    rw [hghF]; exact (algebraMap_mem_adicCompletionIntegers_iff w _).mpr
      ((Place.mem_restrict_iff w).mp (w.restrict E).uniformizer_mem)
  have hπvmem : πv ∈ (w.restrict E).adicCompletionIntegers := by
    rw [hπv]; exact (algebraMap_mem_adicCompletionIntegers_iff _ _).mpr
      (w.restrict E).uniformizer_mem

  have hFw := hfinF w (algebraMap F W₀ g) ghF
  have hFv := fun i => hfinE (w.restrict E) (M i i) πv
  have hFv' := fun i => hfinE (w.restrict E) (M' i i) πv
  have hFpI : FiniteDimensional K (LinearMap.range
      (tateCommRestrict pI (completionMulLeft w (algebraMap F W₀ g)) (completionMulLeft w ghF))) :=
    tateResidue_commFiniteGen w pI
      (sameRangeProjectors_integralProdProj w D) (algebraMap F W₀ g) ghF
  have hD1 : FiniteDimensional K (LinearMap.range
      (tateCommDual (tateProj w) (completionMulLeft w (algebraMap F W₀ g)) (completionMulLeft w ghF))) :=
    finiteDimensional_range_tateCommDual_tateProj w (algebraMap F W₀ g) hghmem
  have hTij' : ∀ (i j : Fin n), FiniteDimensional K (LinearMap.range
      (tateCommDual (tateProj (w.restrict E)) (completionMulLeft (w.restrict E) (M' i j))
        (completionMulLeft (w.restrict E) πv))) := fun i j =>
    finiteDimensional_range_tateCommDual_tateProj (w.restrict E) (M' i j) hπvmem
  have hTii : ∀ (i : Fin n), FiniteDimensional K (LinearMap.range
      (tateCommDual (tateProj (w.restrict E)) (completionMulLeft (w.restrict E) (M i i))
        (completionMulLeft (w.restrict E) πv))) := fun i =>
    finiteDimensional_range_tateCommDual_tateProj (w.restrict E) (M i i) hπvmem

  have hPconj : eD.conj pI = P := by
    apply LinearMap.ext; intro x
    simp only [heD, hpI, integralProdProj, hP, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply]
    rfl
  have hyp301 : eD.conj (tateCommDual pI (completionMulLeft w (algebraMap F W₀ g)) (completionMulLeft w ghF))
      = tateCommDual P (matMulLin (w.restrict E) M') (scalarLin (w.restrict E) πv) := by
    rw [tateCommDual_conj, hPconj, heD, integralBasisEquivFunK_conj_lmulK_algebraMap,
      integralBasisEquivFunK_conj_lmulK_scalar]

  have hBlk' : ∀ (i j : Fin n), FiniteDimensional K (LinearMap.range
      (LinearMap.single K (fun _ : Fin n => V₀) i
        ∘ₗ tateCommDual (tateProj (w.restrict E)) (completionMulLeft (w.restrict E) (M' i j))
            (completionMulLeft (w.restrict E) πv)
        ∘ₗ (LinearMap.proj j : (Fin n → V₀) →ₗ[K] V₀))) :=
    fun i j => finiteDimensional_range_comp_middle _ _ _
  have hBlkI' : ∀ (i : Fin n), FiniteDimensional K (LinearMap.range
      (∑ j, LinearMap.single K (fun _ : Fin n => V₀) i
        ∘ₗ tateCommDual (tateProj (w.restrict E)) (completionMulLeft (w.restrict E) (M' i j))
            (completionMulLeft (w.restrict E) πv)
        ∘ₗ (LinearMap.proj j : (Fin n → V₀) →ₗ[K] V₀))) :=
    fun i => instFinDimRangeSum _ _
  have hBlkSum' : FiniteDimensional K (LinearMap.range
      (∑ i, ∑ j, LinearMap.single K (fun _ : Fin n => V₀) i
        ∘ₗ tateCommDual (tateProj (w.restrict E)) (completionMulLeft (w.restrict E) (M' i j))
            (completionMulLeft (w.restrict E) πv)
        ∘ₗ (LinearMap.proj j : (Fin n → V₀) →ₗ[K] V₀))) := instFinDimRangeSum _ _

  set obj591 := LinearMap.range
    (tateCommDual pI (completionMulLeft w (algebraMap F W₀ g)) (completionMulLeft w ghF)) with hyp480
  have hmapfin : FiniteDimensional K (obj591.map (eD : W₀ →ₗ[K] (Fin n → V₀))) := by
    rw [hyp480, ← range_conj_eq_map, hyp301, tateCommDual_prodTateProj_eq_blockSum]
    exact hBlkSum'
  have hDpI : FiniteDimensional K obj591 :=
    (Submodule.equivMapOfInjective (eD : W₀ →ₗ[K] (Fin n → V₀))
      eD.injective obj591).symm.finiteDimensional
  have hDpI' : FiniteDimensional K (LinearMap.range
      (tateCommDual pI (completionMulLeft w (algebraMap F W₀ g)) (completionMulLeft w ghF))) := hyp480 ▸ hDpI
  have hDeDconj : FiniteDimensional K (LinearMap.range
      (eD.conj (tateCommDual pI (completionMulLeft w (algebraMap F W₀ g)) (completionMulLeft w ghF)))) := by
    rw [range_conj_eq_map, ← hyp480]; exact hmapfin
  have hDP : FiniteDimensional K (LinearMap.range
      (tateCommDual P (matMulLin (w.restrict E) M') (scalarLin (w.restrict E) πv))) :=
    hyp301 ▸ hDeDconj

  simp only
  have hchain : tateRes w (algebraMap F W₀ g) ghF
      = ∑ i, tateRes (w.restrict E) (M' i i) πv := by
    calc tateRes w (algebraMap F W₀ g) ghF
        = tateCommTrace (tateProj w) (completionMulLeft w (algebraMap F W₀ g)) (completionMulLeft w ghF) := rfl
      _ = tateCommTrace pI (completionMulLeft w (algebraMap F W₀ g)) (completionMulLeft w ghF) :=
          tateResidue_projectorIndep w pI
            (sameRangeProjectors_integralProdProj w D)
            (algebraMap F W₀ g) ghF hghmem
      _ = finrankTrace (tateCommDual pI (completionMulLeft w (algebraMap F W₀ g)) (completionMulLeft w ghF)) :=
          tateCommTrace_eq_finrankTrace_tateCommDual
      _ = finrankTrace (eD.conj (tateCommDual pI (completionMulLeft w (algebraMap F W₀ g))
            (completionMulLeft w ghF))) := (finrankTrace_conj eD _).symm
      _ = finrankTrace (tateCommDual P (matMulLin (w.restrict E) M')
            (scalarLin (w.restrict E) πv)) := finrankTrace_congr hyp301
      _ = finrankTrace (∑ i, ∑ j, LinearMap.single K (fun _ : Fin n => V₀) i
            ∘ₗ tateCommDual (tateProj (w.restrict E)) (completionMulLeft (w.restrict E) (M' i j))
                (completionMulLeft (w.restrict E) πv)
            ∘ₗ (LinearMap.proj j : (Fin n → V₀) →ₗ[K] V₀)) :=
          finrankTrace_congr (tateCommDual_prodTateProj_eq_blockSum (w.restrict E) M' πv)
      _ = ∑ i, finrankTrace (tateCommDual (tateProj (w.restrict E))
            (completionMulLeft (w.restrict E) (M' i i)) (completionMulLeft (w.restrict E) πv)) :=
          finrankTrace_blockSum _
      _ = ∑ i, tateRes (w.restrict E) (M' i i) πv := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (tateCommTrace_eq_finrankTrace_tateCommDual
            (pA := tateProj (w.restrict E))).symm

  have hFsum := hfinE (w.restrict E) (∑ i, M' i i) πv
  have hFsumM := hfinE (w.restrict E) (∑ i, M i i) πv
  have htr : (∑ i, M' i i : V₀) = ∑ i, M i i := by
    have h1 : (∑ i, M' i i : V₀) = Algebra.trace V₀ W₀ (algebraMap F W₀ g) := by
      rw [show (Algebra.trace V₀ W₀ (algebraMap F W₀ g) : V₀)
        = LinearMap.trace V₀ W₀ (Algebra.lmul V₀ W₀ (algebraMap F W₀ g)) from rfl,
        LinearMap.trace_eq_matrix_trace (R := V₀) D.basis, hM', Matrix.trace]
      rfl
    have h2 : (∑ i, M i i : V₀) = Algebra.trace V₀ W₀ (algebraMap F W₀ g) := by
      rw [show (Algebra.trace V₀ W₀ (algebraMap F W₀ g) : V₀)
        = LinearMap.trace V₀ W₀ (Algebra.lmul V₀ W₀ (algebraMap F W₀ g)) from rfl,
        LinearMap.trace_eq_matrix_trace (R := V₀) b, hM, Matrix.trace]
      rfl
    rw [h1, h2]
  rw [hchain, tateRes_sum_fst (w.restrict E) Finset.univ (fun i => M' i i) πv hfinE,
    tateRes_sum_fst (w.restrict E) Finset.univ (fun i => M i i) πv hfinE,
    show (∑ i ∈ Finset.univ, M' i i) = ∑ i, M' i i from rfl,
    show (∑ i ∈ Finset.univ, M i i) = ∑ i, M i i from rfl, htr]

theorem tateResidueTraceCompatible_of_integralBasis
    [HasCanonicalLocalResidueKStar K F] [HasCanonicalLocalResidueKStar K E]
    [∀ w : Place K F, w.FiniteResidue] [∀ v : Place K E, v.FiniteResidue]
    (hfinF : TateCommutatorFinite K F) (hfinE : TateCommutatorFinite K E)
    (hIBC : TateIntegralBasisCompatible K F E) :
    TateResidueTraceCompatible K F E hfinF hfinE :=
  tateResidueTraceCompatible_of_blockSum hfinF hfinE
    (tateTraceCompatibleBlockSum_of_integralBasis hfinF hfinE hIBC)

end Headline
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end ModularCurve.TateResidue
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section
section

set_option maxHeartbeats 25600000
set_option synthInstance.maxHeartbeats 6400000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

p2m_open "AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place LinearMap FermatProofs.TateResidueTraceCompatibility.LinearMap Submodule FermatProofs.TateResidueTraceCompatibility.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "finrankTrace tateComm tateComm_apply tateCommRestrict tateCommRestrict_apply tateCommTrace tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft tateRes TateCommutatorFinite TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

section Construct

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]
variable (w : Place K F) [FiniteDimensional E F]
variable [Algebra.IsSeparable (w.restrict E).adicCompletion w.adicCompletion]
variable [Module.IsTorsionFree (w.restrict E).adicCompletionIntegers w.adicCompletion]

attribute [local instance] FermatProofs.S_AlgebraicCurve_tateChainRule.instAlgebraSubtypeMemValuationSubring_fLT
scoped instance instIsLocalizationAlgebraMapSubmonoid :
    haveI : Algebra.IsAlgebraic (w.restrict E).adicCompletion w.adicCompletion :=
      Algebra.IsAlgebraic.of_finite _ _
    haveI := isIntegralClosure_adicCompletionIntegers E w
    IsLocalization (Algebra.algebraMapSubmonoid w.adicCompletionIntegers
      (nonZeroDivisors (w.restrict E).adicCompletionIntegers)) w.adicCompletion := by
  have : Algebra.IsAlgebraic (w.restrict E).adicCompletion w.adicCompletion :=
    Algebra.IsAlgebraic.of_finite _ _
  have := isIntegralClosure_adicCompletionIntegers E w
  exact IsIntegralClosure.isLocalization (w.restrict E).adicCompletionIntegers
    (w.restrict E).adicCompletion w.adicCompletion w.adicCompletionIntegers

def integralBasisDataOf : IntegralBasisData (E := E) w := by
  haveI : Algebra.IsAlgebraic (w.restrict E).adicCompletion w.adicCompletion :=
    Algebra.IsAlgebraic.of_finite _ _
  haveI hIC := isIntegralClosure_adicCompletionIntegers E w
  haveI hPicZeroTorsionFree := free_adicCompletionIntegers (E := E) w
  haveI : IsNoetherian (w.restrict E).adicCompletionIntegers w.adicCompletionIntegers :=
    IsIntegralClosure.isNoetherian (w.restrict E).adicCompletionIntegers
      (w.restrict E).adicCompletion w.adicCompletion w.adicCompletionIntegers

  let c := Module.Free.chooseBasis (w.restrict E).adicCompletionIntegers w.adicCompletionIntegers

  let c' := c.localizationLocalization (w.restrict E).adicCompletion
    (nonZeroDivisors (w.restrict E).adicCompletionIntegers) w.adicCompletion

  have hrank : Module.finrank (w.restrict E).adicCompletionIntegers w.adicCompletionIntegers
      = Module.finrank (w.restrict E).adicCompletion w.adicCompletion :=
    IsIntegralClosure.rank (w.restrict E).adicCompletionIntegers
      (w.restrict E).adicCompletion w.adicCompletion w.adicCompletionIntegers
  let e : Module.Free.ChooseBasisIndex (w.restrict E).adicCompletionIntegers
        w.adicCompletionIntegers
      ≃ Fin (Module.finrank (w.restrict E).adicCompletion w.adicCompletion) :=
    (Fintype.equivFinOfCardEq (by
      rw [← hrank, Module.finrank_eq_card_chooseBasisIndex]))
  let c'' := c'.reindex e
  refine { basis := c'', basis_mem := ?_, mem_integers_iff := ?_ }
  ·
    intro i
    rw [show c'' i = c' (e.symm i) from Module.Basis.reindex_apply c' e i,
      Module.Basis.localizationLocalization_apply]
    exact (c (e.symm i)).2
  ·
    intro y
    constructor
    ·
      intro hy i
      obtain ⟨z, hz⟩ : ∃ z : w.adicCompletionIntegers,
          algebraMap w.adicCompletionIntegers w.adicCompletion z = y := ⟨⟨y, hy⟩, rfl⟩
      rw [← hz, Module.Basis.repr_reindex_apply,
        Module.Basis.localizationLocalization_repr_algebraMap]
      exact (c.repr z (e.symm i)).2
    ·
      intro hrepr
      have hsum : y = ∑ i, c''.repr y i • c'' i := (c''.sum_repr y).symm
      rw [hsum]
      refine sum_mem fun i _ => ?_
      have hci : c'' i ∈ w.adicCompletionIntegers := by
        rw [show c'' i = c' (e.symm i) from Module.Basis.reindex_apply c' e i,
          Module.Basis.localizationLocalization_apply]
        exact (c (e.symm i)).2
      rw [show c''.repr y i • c'' i
        = algebraMap (w.restrict E).adicCompletion w.adicCompletion (c''.repr y i) * c'' i
        from Algebra.smul_def _ _]
      refine mul_mem ?_ hci

      obtain ⟨a, ha⟩ : ∃ a : (w.restrict E).adicCompletionIntegers,
          (a : (w.restrict E).adicCompletion) = c''.repr y i := ⟨⟨_, hrepr i⟩, rfl⟩
      rw [← ha]
      exact (algebraMap (w.restrict E).adicCompletionIntegers w.adicCompletionIntegers a).2

end Construct
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end ModularCurve.TateResidue
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place IsDedekindDomain FermatProofs.TateResidueTraceCompatibility.IsDedekindDomain TensorProduct FermatProofs.TateResidueTraceCompatibility.TensorProduct"
open AlgebraicCurve.ResidueFieldTraceCompat

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace FiberCompletionSemilocal
p2m_open "ModularCurve"

section FiberAlgebra

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F] [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]

scoped instance fiberCompletionSemilocal_instAlgebraFiberCompletion (v : Place K E) (w' : v.fiber F) :
    Algebra v.adicCompletion w'.1.adicCompletion := by
  rcases w' with ⟨w', hw'⟩
  have hv : w'.restrict E = v := Place.mem_fiber.mp hw'
  subst hv
  exact algebraAdicCompletionComap E w'

scoped instance fiberCompletionSemilocal_instIsScalarTowerFiberCompletion (v : Place K E) (w' : v.fiber F) :
    IsScalarTower E v.adicCompletion w'.1.adicCompletion := by
  rcases w' with ⟨w', hw'⟩
  have hv : w'.restrict E = v := Place.mem_fiber.mp hw'
  subst hv
  refine IsScalarTower.of_algebraMap_eq fun e => ?_
  rw [show algebraMap E w'.adicCompletion e = algebraMap F w'.adicCompletion (algebraMap E F e)
    from IsScalarTower.algebraMap_apply E F w'.adicCompletion e]
  exact placeCompletionComap_algebraMap_algebraMap E w' e

end FiberAlgebra
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section SemilocalDiag

variable {K : Type*} (F : Type*) [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F] [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]

def completionSemilocalComponent (v : Place K E) (w' : v.fiber F) :
    v.adicCompletion ⊗[E] F →ₐ[v.adicCompletion] w'.1.adicCompletion :=
  Algebra.TensorProduct.lift (Algebra.ofId v.adicCompletion w'.1.adicCompletion)
    (IsScalarTower.toAlgHom E F w'.1.adicCompletion) (fun _ _ => mul_comm _ _)

@[scoped simp]
theorem completionSemilocalComponent_tmul (v : Place K E) (w' : v.fiber F)
    (c : v.adicCompletion) (g : F) :
    completionSemilocalComponent F v w' (c ⊗ₜ[E] g)
      = algebraMap v.adicCompletion w'.1.adicCompletion c
          * algebraMap F w'.1.adicCompletion g := by
  unfold completionSemilocalComponent
  rw [Algebra.TensorProduct.lift_tmul]
  rfl

variable {F}

end SemilocalDiag
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section PerComponentSurjective

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F] [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]
variable [FiniteDimensional E F]

theorem completionLinearCombination_surjective
    (w' : Place K F) {ι : Type*} [Fintype ι] (b : Module.Basis ι E F) :
    Function.Surjective (placeCompletionLinearCombination E w' b) := by
  let := placeCompletionRankOne (K := K) (w'.restrict E)
  let : NontriviallyNormedField (w'.restrict E).adicCompletion :=
    Valued.toNontriviallyNormedField (w'.restrict E).adicCompletion
      (WithZero (Multiplicative ℤ))
  rw [← Set.range_eq_univ, ← LinearMap.coe_range,
    ← (LinearMap.range (placeCompletionLinearCombination E w' b))
        |>.closed_of_finiteDimensional.closure_eq]
  exact (denseRange_completionLinearCombination E w' b).closure_range

theorem completionSemilocalComponent_surjective (v : Place K E) (w' : v.fiber F) :
    Function.Surjective (completionSemilocalComponent F v w') := by
  rcases w' with ⟨w', hw'⟩
  have hv : w'.restrict E = v := Place.mem_fiber.mp hw'
  subst hv
  intro y
  let b := Module.finBasis E F
  obtain ⟨c, hc⟩ := completionLinearCombination_surjective w' b y
  refine ⟨∑ i, c i ⊗ₜ[E] b i, ?_⟩
  rw [map_sum, ← hc]
  unfold placeCompletionLinearCombination
  rw [Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [completionSemilocalComponent_tmul, Algebra.smul_def]

end PerComponentSurjective
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

section SemilocalBijectivity

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]

scoped instance fiberCompletionSemilocal_instModuleFiberCompletion
    [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]
    (v : Place K E) (w' : v.fiber F) :
    Module v.adicCompletion w'.1.adicCompletion :=
  Algebra.toModule

end SemilocalBijectivity
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end ModularCurve.FiberCompletionSemilocal
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal"
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal"
end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal"

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place IsDedekindDomain FermatProofs.TateResidueTraceCompatibility.IsDedekindDomain TensorProduct FermatProofs.TateResidueTraceCompatibility.TensorProduct IsLocalRing FermatProofs.TateResidueTraceCompatibility.IsLocalRing"
p2m_open_scoped "AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place Valued FermatProofs.TateResidueTraceCompatibility.Valued NNReal FermatProofs.TateResidueTraceCompatibility.NNReal WithZero FermatProofs.TateResidueTraceCompatibility.WithZero"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace FiberCompletionSeparable
p2m_open "ModularCurve"

open ModularCurve.FiberCompletionSemilocal

section IsSeparableLift

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]

theorem isSeparable_algebraMap_fiberCompletion
    [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]
    [FiniteDimensional E F] [Algebra.IsSeparable E F]
    (v : Place K E) (w' : v.fiber F) (g : F) :
    IsSeparable v.adicCompletion (algebraMap F w'.1.adicCompletion g) := by

  have hroot : Polynomial.aeval (R := v.adicCompletion)
      (algebraMap F w'.1.adicCompletion g)
      ((minpoly E g).map (algebraMap E v.adicCompletion)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap,
      show algebraMap F w'.1.adicCompletion g
          = IsScalarTower.toAlgHom E F w'.1.adicCompletion g from rfl,
      Polynomial.aeval_algHom_apply, minpoly.aeval, _root_.map_zero]

  have hmapsep : ((minpoly E g).map (algebraMap E v.adicCompletion)).Separable :=
    Polynomial.Separable.map (Algebra.IsSeparable.isSeparable E g)
  exact hmapsep.of_dvd (minpoly.dvd v.adicCompletion _ hroot)

set_option maxHeartbeats 16000000 in
set_option synthInstance.maxHeartbeats 8000000 in

theorem isSeparable_fiberCompletion
    [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]
    [FiniteDimensional E F] [Algebra.IsSeparable E F]
    (v : Place K E) (w' : v.fiber F) :
    Algebra.IsSeparable v.adicCompletion w'.1.adicCompletion := by

  have hgen : Algebra.adjoin v.adicCompletion
      (Set.range (algebraMap F w'.1.adicCompletion)) = ⊤ := by
    rw [Algebra.eq_top_iff]
    intro y
    obtain ⟨x, rfl⟩ := completionSemilocalComponent_surjective v w' y
    induction x using TensorProduct.induction_on with
    | zero => simp only [_root_.map_zero]; exact zero_mem _
    | tmul c g =>
      rw [completionSemilocalComponent_tmul, ← Algebra.smul_def]
      exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self g)) c
    | add x y hx hy => rw [map_add]; exact add_mem hx hy

  have hsep : ∀ x ∈ Set.range (algebraMap F w'.1.adicCompletion),
      IsSeparable v.adicCompletion x := by
    rintro _ ⟨g, rfl⟩
    exact isSeparable_algebraMap_fiberCompletion v w' g

  have hgenI : IntermediateField.adjoin v.adicCompletion
      (Set.range (algebraMap F w'.1.adicCompletion)) = ⊤ := by
    rw [eq_top_iff]; intro x _
    exact IntermediateField.algebra_adjoin_le_adjoin _ _ (hgen ▸ Algebra.mem_top)

  have hsepAdj : Algebra.IsSeparable v.adicCompletion
      (IntermediateField.adjoin v.adicCompletion
        (Set.range (algebraMap F w'.1.adicCompletion))) :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable v.adicCompletion
      w'.1.adicCompletion).mpr hsep
  rw [hgenI] at hsepAdj
  exact Algebra.IsSeparable.of_algHom v.adicCompletion
    (⊤ : IntermediateField v.adicCompletion w'.1.adicCompletion)
    (IntermediateField.topEquiv (F := v.adicCompletion)
      (E := w'.1.adicCompletion)).symm.toAlgHom

end IsSeparableLift
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal"

p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal"

end ModularCurve.FiberCompletionSeparable
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal"
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal"
end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal"

section
section

set_option maxHeartbeats 25600000
set_option synthInstance.maxHeartbeats 9600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

p2m_open "AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place LinearMap FermatProofs.TateResidueTraceCompatibility.LinearMap Submodule FermatProofs.TateResidueTraceCompatibility.Submodule"
p2m_open "ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSeparable"

noncomputable section

namespace ModularCurve
p2m_export "ModularCurve" "TateResidue.TateCommutatorFinite TateResidue.TateResidueTraceCompatible"
namespace TateResidue
p2m_export "ModularCurve.TateResidue" "finrankTrace tateComm tateComm_apply tateCommRestrict tateCommRestrict_apply tateCommTrace tateComm_eq_of_commute adicIntegersKSubmod tateProj completionMulLeft tateRes TateCommutatorFinite TateResidueTraceCompatible"
p2m_open "ModularCurve.TateResidue ModularCurve"

section IsSeparableLift

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]

theorem isSeparable_completion_of_global
    [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]
    [FiniteDimensional E F] [Algebra.IsSeparable E F]
    (w : Place K F) :
    Algebra.IsSeparable (w.restrict E).adicCompletion w.adicCompletion :=
  isSeparable_fiberCompletion (K := K) (F := F) (E := E)
    (w.restrict E) ⟨w, Place.restrict_mem_fiber w⟩

end IsSeparableLift
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal"

section IsTorsionFree

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]

attribute [local instance] FermatProofs.S_AlgebraicCurve_tateChainRule.instAlgebraSubtypeMemValuationSubring_fLT
theorem isTorsionFree_integersCompletion (w : Place K F) :
    Module.IsTorsionFree (w.restrict E).adicCompletionIntegers w.adicCompletion :=
  .trans_faithfulSMul (w.restrict E).adicCompletionIntegers (w.restrict E).adicCompletion
    w.adicCompletion

end IsTorsionFree
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal"

section Headline

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]

theorem tateIntegralBasisCompatible_of_isSeparable [Algebra.IsSeparable E F] :
    TateIntegralBasisCompatible K F E := by
  intro _ _ _ w
  have := isSeparable_completion_of_global (K := K) (E := E) w
  have := isTorsionFree_integersCompletion (K := K) (E := E) w
  exact ⟨integralBasisDataOf w⟩

theorem _root_.AlgebraicCurve.tateResidueTraceCompatible_of_isSeparable [Algebra.IsSeparable E F]
    [HasCanonicalLocalResidueKStar K F] [HasCanonicalLocalResidueKStar K E]
    [∀ w : Place K F, w.FiniteResidue] [∀ v : Place K E, v.FiniteResidue]
    (hfinF : TateCommutatorFinite K F) (hfinE : TateCommutatorFinite K E) :
    TateResidueTraceCompatible K F E hfinF hfinE :=
  tateResidueTraceCompatible_of_integralBasis hfinF hfinE
    tateIntegralBasisCompatible_of_isSeparable

end Headline
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal"

end ModularCurve.TateResidue
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal"
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal"

end
p2m_reactivate "FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place FermatProofs.TateResidueTraceCompatibility.ModularCurve FermatProofs.TateResidueTraceCompatibility.ModularCurve.PlaceCompletionComparison FermatProofs.TateResidueTraceCompatibility.ModularCurve.TateResidue FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal"

end TateResidueTraceCompatibility
end FermatProofs
end

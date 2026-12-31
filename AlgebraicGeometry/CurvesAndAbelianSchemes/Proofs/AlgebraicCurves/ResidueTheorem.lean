import ForMathlib.Compatibility.ShortNames
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Residues.ResidueTraceCompletionCommute
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RationalFunctionField.ResidueTheorem
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.FrobeniusOnPic0
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.Places.ExistsPositiveOrder
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Differentials.CanonicalDivisor
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceOrder.StrictUltrametricEquality
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RationalFunctionField.FiniteZerosAndPoles
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RationalFunctionField.IsCurve
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RationalFunctionField.NonfinitePlaceExistence
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RationalFunctionField.NonfinitePlaceUniqueness
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RationalFunctionField.PlaceAtInfinityOrder
namespace FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 6400000
set_option maxHeartbeats 12800000

section
namespace IsLocalRing p2m_export "IsLocalRing" "isField_iff_maximalIdeal_eq eq_maximalIdeal ResidueField maximalIdeal residue_eq_zero_iff maximalIdeal.isMaximal mem_maximalIdeal ResidueField.mapEquiv notMem_maximalIdeal residue_surjective local_hom_TFAE residue" end IsLocalRing
end
namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Place.ext Place.deg Place.FiniteResidue Place.ord Divisor Divisor.degree Divisor.degree_single HasPrincipalDivisors Pic0 Place.ofHeightOneSpectrum Place.ofHeightOneSpectrum_toValuationSubring HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring IsCurveOver Place.ordDifferential diagonalHom diagonalHom_apply diagonal_mem_adeleSpace HasCanonicalDivisor HasLocalResidue HasCanonicalLocalResidueKStar kaehlerResidueTerm kaehlerResidueTermKFam kaehlerResidueTermKFam_apply kaehlerResidueTermKFam_support_finite_of_adeleSpace weilOfKaehlerK weilOfKaehlerK_apply ResidueTheoremK HasCanonicalLocalResidueKStar.dataKStar Place.mem_fiber Place.valuationSubringAlgebra kaehlerPullback kaehlerCotrace localResidueOnCompletion completionTraceAtPlace CompletionTraceSumFormula FiberKaehlerCotraceResidueIdentityK CotraceResidueIdentityOnFiberLocalizedK residueTraceCompletionCommute Place.ord_prod"
p2m_open "AlgebraicCurve"
end AlgebraicCurve
namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
namespace ResidueFieldTraceCompat
p2m_open "AlgebraicCurve"
end AlgebraicCurve.ResidueFieldTraceCompat
namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
namespace Place
p2m_export "AlgebraicCurve.Place" "coe_algebraMap ResidueField heightOneSpectrum adicValuation adicValuation_ne_zero adicValuation_coe_eq_one_iff ord_zero ord_one ord_mul ord_inv ord_coe_irreducible ord_unit_smul_zpow exists_unit_mul_zpow ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk dCoord DCoordGenerates dCoord_ne_zero differentialCoeff exists_eq_smul_dCoord differentialCoeff_smul_dCoord differentialCoeff_smul uniformizer CanonicalLocalResidueDataK localResidue differentialCoeff_ne_zero ramificationIndex ramificationIndex_pos restrict restrictInclusion inertiaDeg deg_restrict_mul_inertiaDeg fiber mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos integralClosureAt algebraMap_integralClosureAt_injective maximalIdeal_ne_bot forall_mem_of_restrict_eq fiberCenter mem_fiberCenter_iff_ord_pos toValuationSubring_eq_of_restrict_eq algebraMap_integralClosureAt_ne_zero ord_algebraMap_integralClosureAt fiberCenter_liesOver placeOfPrime restrict_placeOfPrime fiberCenter_placeOfPrime eq_of_fiberCenter_eq adicCompletion adicCompletionIntegers placeCompletionComap valued_adicCompletionComap placeCompletionIntegersComap placeCompletionIntegersComap_coe placeCompletionRankOne placeCompletionAbsoluteValue placeCompletionComap_algebraMap_algebraMap finiteDimensional_adicCompletion placeCompletionTraceOnField regularSubmodule poleSubmodule uniformizer_pow_ne_zero ord_uniformizer_pow poleSubmodule_mono iSup_poleSubmodule_eq_top exists_mem_poleSubmodule canonicalLocalResidueDataK_agree_on_poleSubmodule_of_surj ord_prod"
p2m_open "AlgebraicCurve.Place AlgebraicCurve"
end AlgebraicCurve.Place
namespace FLT
namespace PlaceCompletionType
end FLT.PlaceCompletionType
namespace FLT
namespace CompletionAlgebraWireStructure
end FLT.CompletionAlgebraWireStructure
namespace FLT
namespace CompletionFiniteDimensional
end FLT.CompletionFiniteDimensional
namespace FLT
namespace CrossPlaceTraceDecomposition
end FLT.CrossPlaceTraceDecomposition
namespace FunctionField
p2m_export "FunctionField" "algebraMap_injective inftyValuation inftyValuation.X"
p2m_open "FunctionField"
end FunctionField
namespace IntermediateField
p2m_export "IntermediateField" "mk val isIntegral_iff algebra_adjoin_le_adjoin lift ext algebraMap_apply smul_def adjoin comap topEquiv mem_top restrictScalars subset_adjoin smul_mem restrict map"
p2m_open "IntermediateField"
end IntermediateField
namespace IsDedekindDomain
p2m_export "IsDedekindDomain" "mem_primesOverFinset_iff HeightOneSpectrum.valuationSubringAtPrime HeightOneSpectrum.valuation_of_algebraMap HeightOneSpectrum.intValuation_le_pow_iff_mem HeightOneSpectrum.valuation_eq_one_iff_notMem HeightOneSpectrum.asIdeal HeightOneSpectrum.valuedAdicCompletion_eq_valuation' HeightOneSpectrum.intValuation_ne_zero HeightOneSpectrum.adicCompletion HeightOneSpectrum.adicCompletionIntegers HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring HeightOneSpectrum.adicCompletionIntegers.integers HeightOneSpectrum.ext mk HeightOneSpectrum HeightOneSpectrum.completionIdeal HeightOneSpectrum.mem_completionIdeal_iff HeightOneSpectrum.adicCompletion.exists_uniformizer HeightOneSpectrum.adicCompletion.maximalIdeal_eq_span_uniformizer HeightOneSpectrum.adicCompletion.mem_completionIdeal_pow"
p2m_open "IsDedekindDomain"
end IsDedekindDomain
namespace IsDedekindDomain
p2m_export "IsDedekindDomain" "mem_primesOverFinset_iff HeightOneSpectrum.valuationSubringAtPrime HeightOneSpectrum.valuation_of_algebraMap HeightOneSpectrum.intValuation_le_pow_iff_mem HeightOneSpectrum.valuation_eq_one_iff_notMem HeightOneSpectrum.asIdeal HeightOneSpectrum.valuedAdicCompletion_eq_valuation' HeightOneSpectrum.intValuation_ne_zero HeightOneSpectrum.adicCompletion HeightOneSpectrum.adicCompletionIntegers HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring HeightOneSpectrum.adicCompletionIntegers.integers HeightOneSpectrum.ext mk HeightOneSpectrum"
namespace HeightOneSpectrum
p2m_export "IsDedekindDomain.HeightOneSpectrum" "ofPrime valuationSubringAtPrime valuation_of_algebraMap intValuation_le_pow_iff_mem isMaximal valuation_eq_one_iff_notMem mk intValuation_singleton asIdeal comap isPrime valuedAdicCompletion_eq_valuation' intValuation_ne_zero adicCompletion valuation ne_bot adicCompletionIntegers valuationSubringAtPrime_eq_valuationSubring valuedAdicCompletion_surjective adicCompletionIntegers.integers valuation_exists_uniformizer irreducible prime intValuation ResidueFieldEquivCompletionResidueField"
p2m_open "IsDedekindDomain.HeightOneSpectrum IsDedekindDomain"
end IsDedekindDomain.HeightOneSpectrum
namespace IsLocalRing
p2m_export "IsLocalRing" "isField_iff_maximalIdeal_eq eq_maximalIdeal ResidueField maximalIdeal residue_eq_zero_iff maximalIdeal.isMaximal mem_maximalIdeal ResidueField.mapEquiv notMem_maximalIdeal residue_surjective local_hom_TFAE residue"
p2m_open "IsLocalRing"
end IsLocalRing
namespace KaehlerDifferential
p2m_export "KaehlerDifferential" "tensorKaehlerEquivOfFormallyEtale finite mapBaseChange_tmul D span_range_derivation range_mapBaseChange mapBaseChange map_D map"
p2m_open "KaehlerDifferential"
end KaehlerDifferential
namespace LinearMap
p2m_export "LinearMap" "coe_comp range sub_apply coe_range add_apply trace_eq_matrix_trace trace_baseChange map_span codRestrict inr smul_apply mk ker_eq_top coe_coe ext range_eq_top comp isIntegral trace injective_iff_surjective_of_finrank_eq_finrank single baseChange restrictScalars ker inl mem_ker comp_apply mem_range_self restrict mulRight"
p2m_open "LinearMap"
end LinearMap
namespace ModularCurve
p2m_export "ModularCurve" "ResidueTraceCompletion.ResidueCommutesWithCompletionTrace"
p2m_open "ModularCurve"
end ModularCurve
namespace ModularCurve
namespace FiberCompletionSemilocal
p2m_open "ModularCurve"
end ModularCurve.FiberCompletionSemilocal
namespace ModularCurve
namespace FiberCompletionSeparable
p2m_open "ModularCurve"
end ModularCurve.FiberCompletionSeparable
namespace ModularCurve
namespace ResidueTraceCompletion
p2m_open "ModularCurve.ResidueTraceCompletion ModularCurve"
end ModularCurve.ResidueTraceCompletion
namespace ModularCurve
namespace ResidueTheorem₂
p2m_open "ModularCurve"
end ModularCurve.ResidueTheorem₂
namespace ModularCurve
namespace ResidueTheorem₃
p2m_open "ModularCurve"
end ModularCurve.ResidueTheorem₃
namespace ModularCurve
namespace TateResidue
p2m_open "ModularCurve.TateResidue ModularCurve"
end ModularCurve.TateResidue
namespace ModularCurve
namespace TateResidueTheorem
p2m_open "ModularCurve"
end ModularCurve.TateResidueTheorem
namespace ModularCurve
namespace ElevenA1
p2m_open "ModularCurve"
end ModularCurve.ElevenA1
namespace ModularCurve
namespace CotraceResidueComparison
p2m_open "ModularCurve"
end ModularCurve.CotraceResidueComparison
namespace ModularCurve
namespace CohenCoefficientField
p2m_open "ModularCurve"
end ModularCurve.CohenCoefficientField
namespace ModularCurve
namespace FiberLocalizedPolarApprox
p2m_open "ModularCurve"
end ModularCurve.FiberLocalizedPolarApprox
namespace Modularity
namespace TraceSemilinearity
end Modularity.TraceSemilinearity
namespace Module
p2m_export "Module" "Injective finrank_pi_fintype support Free.chooseBasis Free.ChooseBasisIndex finrank_eq_card_basis Basis.singleton finrank Free mk finrank_self Free.of_basis restrictScalars finrank_tensorProduct IsNoetherian.finite finBasis finrank_pos mem_support_iff Basis"
p2m_open "Module"
end Module
namespace MonoidWithZeroHom
p2m_export "MonoidWithZeroHom" "ext mk coe_coe comp_apply inl coe_comp comp inr"
p2m_open "MonoidWithZeroHom"
end MonoidWithZeroHom
namespace NNReal
p2m_export "NNReal" "rpow_le_rpow sub_div rpow_natCast smul_def coe_pow coe_le_coe one_rpow coe_inj rpow_mul coe_eq_zero rpow_one ne_iff coe_nonneg"
p2m_open "NNReal"
end NNReal
namespace NumberField
p2m_export "NumberField" "mk"
p2m_open "NumberField"
end NumberField
namespace Polynomial
p2m_export "Polynomial" "C X X_mul_divX_add coeff_natDegree support aeval_map_algebraMap aeval_def natDegree_mul eval₂_eq_sum_range leadingCoeff coeff algebraMap_eq aeval_X_left_apply divX aeval ext_iff degree mapEquiv aeval_C coe_inj toSubring degree_sub_le coe_pow map lifts_and_degree_eq_and_monic degree_C degree_ne_bot Monic comp natDegree_X_pow natDegree_pow not_isField sum derivative_mul Separable leadingCoeff_C natDegree X_ne_zero degree_mul_le leadingCoeff_mul mem_support_iff derivative aeval_X erase lifts_iff_coeff_lifts algebraMap_apply coeff_divX coeff_eq_zero_of_natDegree_lt eval_map ext degree_eq_natDegree funext isUnit_iff ring aeval_algHom_apply lifts degree_mul Separable.map leadingCoeff_ne_zero"
p2m_open "Polynomial"
end Polynomial
namespace Polynomial
p2m_export "Polynomial" "C X X_mul_divX_add coeff_natDegree support aeval_map_algebraMap aeval_def natDegree_mul eval₂_eq_sum_range leadingCoeff coeff algebraMap_eq aeval_X_left_apply divX aeval ext_iff degree mapEquiv aeval_C coe_inj toSubring degree_sub_le coe_pow map lifts_and_degree_eq_and_monic degree_C degree_ne_bot Monic comp natDegree_X_pow natDegree_pow not_isField sum derivative_mul Separable leadingCoeff_C natDegree X_ne_zero degree_mul_le leadingCoeff_mul mem_support_iff derivative aeval_X erase lifts_iff_coeff_lifts algebraMap_apply coeff_divX coeff_eq_zero_of_natDegree_lt eval_map ext degree_eq_natDegree funext isUnit_iff ring aeval_algHom_apply lifts degree_mul Separable.map leadingCoeff_ne_zero"
namespace Bivariate
p2m_open "Polynomial.Bivariate Polynomial"
end Polynomial.Bivariate
namespace Submodule
p2m_export "Submodule" "quotEquivOfEq Quotient.eq span_singleton_le_iff_mem mk smul_mem mem_iSup_of_mem Quotient.mk span restrictScalars span_le mem_iSup_of_directed mem_top mem_span_singleton baseChange zero map_span coe_eq_zero Quotient.mk_surjective map closure_eq topEquiv smul_def closed_of_finiteDimensional ext span_zero_singleton add span_singleton_eq_bot comap comap_mono"
p2m_open "Submodule"
end Submodule
namespace TensorProduct
p2m_export "TensorProduct" "congr lift_mk lift mk ext tmul map Algebra.smul_def mk_surjective"
p2m_open "TensorProduct"
end TensorProduct
namespace Valuation
p2m_export "Valuation" "norm_add_le map_add' valuationSubring ext mem_valuationSubring_iff map_sub map IsTrivialOn.valuation_algebraMap_le_one Integers.isIntegrallyClosed valuationSubring_isDiscreteValuationRing Integers IsRankOneDiscrete ne_zero_iff valuationSubring_eq_top_iff congr RankOne.hom map_neg coe_coe IsTrivialOn restrict norm_def comap mk IsEquiv norm_nonneg RankOne norm"
p2m_open "Valuation"
end Valuation
namespace Valuation
p2m_export "Valuation" "norm_add_le map_add' valuationSubring ext mem_valuationSubring_iff map_sub map IsTrivialOn.valuation_algebraMap_le_one Integers.isIntegrallyClosed valuationSubring_isDiscreteValuationRing Integers IsRankOneDiscrete ne_zero_iff valuationSubring_eq_top_iff congr RankOne.hom map_neg coe_coe IsTrivialOn restrict norm_def comap mk IsEquiv norm_nonneg RankOne norm"
namespace IsRankOneDiscrete
p2m_export "Valuation.IsRankOneDiscrete" "mk"
p2m_open "Valuation.IsRankOneDiscrete Valuation"
end Valuation.IsRankOneDiscrete
namespace Valued
p2m_export "Valued" "mk toNormedField.norm_def v toNontriviallyNormedField toNormedField.norm_le_one_iff toNormedField ResidueField maximalIdeal"
p2m_open "Valued"
end Valued
namespace WeierstrassCurve
p2m_export "WeierstrassCurve" "Affine map mk isIntegral_iff IsIntegral baseChange j"
p2m_open "WeierstrassCurve"
end WeierstrassCurve
namespace WeierstrassCurve
p2m_export "WeierstrassCurve" "Affine map mk isIntegral_iff IsIntegral baseChange j"
namespace Affine
p2m_export "WeierstrassCurve.Affine" "CoordinateRing map baseChange FunctionField"
p2m_open "WeierstrassCurve.Affine WeierstrassCurve"
end WeierstrassCurve.Affine
namespace WithZero
p2m_export "WithZero" "log_le_log map coe_le_coe exp_lt_exp log_zpow coe_inj exp_neg log_exp exp_ne_zero log exp exp_zero log_mul lift coe_pow le log_one exp_le_exp exp_log exp_injective"
p2m_open "WithZero"
end WithZero
namespace WithZeroMulInt
p2m_export "WithZeroMulInt" "toNNReal"
p2m_open "WithZeroMulInt"
end WithZeroMulInt

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod"
p2m_open "AlgebraicCurve.Place"

variable {K F}

variable (v : Place K F)

end Place

namespace Divisor
p2m_export "AlgebraicCurve.Divisor" "smul_def smul_apply degree_smul"
p2m_open "AlgebraicCurve.Divisor"

variable {K F}

end Divisor

namespace Pic0
p2m_export "AlgebraicCurve.Pic0" "mk mk_surjective"
p2m_open "AlgebraicCurve.Pic0"

variable {K F}

end Pic0

namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod"
p2m_open "AlgebraicCurve.Place"

p2m_open_scoped "Pointwise"

variable {K F}
variable (σ : F ≃ₐ[K] F)

variable (v : Place K F)

end Place

namespace Divisor
p2m_open "AlgebraicCurve.Divisor"

p2m_open_scoped "Pointwise"

variable {K F}

end Divisor

namespace Pic0
p2m_open "AlgebraicCurve.Pic0"

p2m_open_scoped "Pointwise"

variable {K F}

end Pic0

namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod"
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

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod"
p2m_open "AlgebraicCurve.Place"

section SinglePlace

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

private theorem _root_.AlgebraicCurve.Place.ord_nonneg_of_mem {f : F} (hf : f ∈ v.toValuationSubring) : 0 ≤ v.ord f :=
  _root_.AlgebraicCurve.Place.ord_nonneg_of_mem₂ v hf

private theorem _root_.AlgebraicCurve.Place.mem_of_ord_nonneg {f : F} (hf : f ≠ 0) (h : 0 ≤ v.ord f) :
    f ∈ v.toValuationSubring := _root_.AlgebraicCurve.Place.mem_of_ord_nonneg₂ v hf h

private theorem _root_.AlgebraicCurve.Place.mem_iff_ord_nonneg {f : F} (hf : f ≠ 0) :
    f ∈ v.toValuationSubring ↔ 0 ≤ v.ord f :=
  ⟨v.ord_nonneg_of_mem, v.mem_of_ord_nonneg hf⟩

private theorem _root_.AlgebraicCurve.Place.exists_ord_pos : ∃ f : F, f ≠ 0 ∧ 0 < v.ord f :=
  _root_.FermatProofs.S_AlgebraicCurve_Place_exists_ord_pos.AlgebraicCurve.Place.rowMain v

end SinglePlace

end Place

end AlgebraicCurve

end
end

end

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing"
p2m_open_scoped "Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod"
p2m_open "AlgebraicCurve.Place"

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

end Place

namespace RationalFunctionField
p2m_export "AlgebraicCurve.RationalFunctionField" "heightOneSpectrumOfIrreducible_asIdeal finitePlace"

variable (K : Type*) [Field K]

section PlaceInfty

variable [DecidableEq (RatFunc K)]

attribute [local instance] AlgebraicCurve.RationalFunctionField.nontrivial_valueGroup_inftyValuation

def placeInfty : Place K (RatFunc K) where
  toValuationSubring := (RatFunc.inftyValuation K).valuationSubring
  algebraMap_mem' a := by
    rw [Valuation.mem_valuationSubring_iff]
    exact Valuation.IsTrivialOn.valuation_algebraMap_le_one (v := RatFunc.inftyValuation K) a
  ne_top' := by
    simp only [ne_eq, Valuation.valuationSubring_eq_top_iff, not_not]
    infer_instance
  isPrincipalIdealRing' :=
    (Valuation.valuationSubring_isDiscreteValuationRing
      (RatFunc.inftyValuation K)).toIsPrincipalIdealRing

@[scoped simp]
theorem placeInfty_toValuationSubring :
    (placeInfty K).toValuationSubring = (RatFunc.inftyValuation K).valuationSubring := rfl

theorem inftyValuation_isEquiv_adicValuation :
    (RatFunc.inftyValuation K).IsEquiv (placeInfty K).adicValuation :=
  (placeInfty K).isEquiv_adicValuation_of_valuationSubring_eq rfl

theorem placeInfty_ne_ofHeightOneSpectrum (w : HeightOneSpectrum K[X]) :
    placeInfty K ≠ Place.ofHeightOneSpectrum w :=
  _root_.FermatProofs.S_AlgebraicCurve_RationalFunctionField_exists_forall_ne_ofHeightOneSpectrum.AlgebraicCurve.RationalFunctionField.placeInfty'_ne_ofHeightOneSpectrum K w

end PlaceInfty

variable {K}

theorem eq_ofHeightOneSpectrum_or_eq_placeInfty [DecidableEq (RatFunc K)]
    (v : Place K (RatFunc K)) :
    (∃ w : HeightOneSpectrum K[X], v = Place.ofHeightOneSpectrum w) ∨ v = placeInfty K :=
  _root_.FermatProofs.S_AlgebraicCurve_RationalFunctionField_subsingleton_setOf_forall_ne_ofHeightOneSpectrum.AlgebraicCurve.RationalFunctionField.eq_ofHeightOneSpectrum_or_eq_placeInfty' v

section DegInfty

variable (K) [DecidableEq (RatFunc K)]

theorem deg_placeInfty : (placeInfty K).deg = 1 :=
  _root_.FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.RationalFunctionField.deg_placeInfty K

end DegInfty

end RationalFunctionField
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod"
p2m_open "AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"

section SupportTransfer

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F'] [Algebra F F']
  [FiniteDimensional F F']

variable (w : Place K F')

omit [FiniteDimensional F F'] in

private theorem _root_.AlgebraicCurve.Place.aeval_mem {Q : Polynomial F} {x : F'}
    (hcoeff : ∀ i, algebraMap F F' (Q.coeff i) ∈ w.toValuationSubring)
    (hx : x ∈ w.toValuationSubring) :
    Polynomial.aeval x Q ∈ w.toValuationSubring := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hcoeff i) (pow_mem hx i)

private theorem _root_.AlgebraicCurve.Place.exists_coeff_ord_ne_zero {f : F'} (hf : f ≠ 0) (hford : w.ord f ≠ 0) :
    ∃ i < (minpoly F f).natDegree, (minpoly F f).coeff i ≠ 0 ∧
      w.ord (algebraMap F F' ((minpoly F f).coeff i)) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  set P := minpoly F f with hPdef
  have hint : _root_.IsIntegral F f := Algebra.IsIntegral.isIntegral f
  have hmonic : P.Monic := minpoly.monic hint
  have hdeg : 0 < P.natDegree := minpoly.natDegree_pos hint
  have hc0 : P.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hf

  have hcoeff : ∀ i, algebraMap F F' (P.coeff i) ∈ w.toValuationSubring := by
    intro i
    rcases lt_trichotomy i P.natDegree with hi | hi | hi
    · rcases eq_or_ne (P.coeff i) 0 with h0 | h0
      · simp [h0]
      · exact w.mem_of_ord_nonneg (by simpa using h0) (by have := hcon i hi h0; omega)
    · subst hi
      simp [hmonic.coeff_natDegree]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt hi]

  have hfmem : f ∈ w.toValuationSubring := by
    refine w.mem_of_eval_monic_eq_zero (P := P.map (algebraMap F F')) (hmonic.map _)
      (fun i => by simpa using hcoeff i) ?_
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, hPdef, minpoly.aeval]

  have hfpos : 0 < w.ord f := lt_of_le_of_ne (w.ord_nonneg_of_mem hfmem) (Ne.symm hford)

  have hkey : algebraMap F F' (P.coeff 0) = -(f * Polynomial.aeval f P.divX) := by
    have hsplit : Polynomial.aeval f (Polynomial.X * P.divX + Polynomial.C (P.coeff 0))
        = (0 : F') := by rw [P.X_mul_divX_add]; exact minpoly.aeval F f
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hsplit
    linear_combination hsplit
  have hcof_mem : Polynomial.aeval f P.divX ∈ w.toValuationSubring :=
    w.aeval_mem (fun i => by rw [Polynomial.coeff_divX]; exact hcoeff (i + 1)) hfmem
  have hcof_ne : Polynomial.aeval f P.divX ≠ 0 := by
    intro h
    rw [h, mul_zero, _root_.neg_zero] at hkey
    exact hc0 (by simpa using hkey)

  have hpos0 : 0 < w.ord (algebraMap F F' (P.coeff 0)) := by
    rw [hkey, w.ord_neg, w.ord_mul hf hcof_ne]
    have := w.ord_nonneg_of_mem hcof_mem
    omega
  have := hcon 0 hdeg hc0
  omega

p2m_export "AlgebraicCurve.Place" "exists_coeff_ord_ne_zero"
end SupportTransfer
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"

end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod"
p2m_open "AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"

variable {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [FiniteDimensional F F'] [Algebra.IsSeparable F F']

attribute [local instance 0] valuationSubringAlgebra

section Setup

variable (v : Place K F)

scoped instance (priority := 100) instIsScalarTowerSubtypeMemValuationSubringToValuationSubring_algebraicGeometry : IsScalarTower v.toValuationSubring F F' :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

end Setup
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"

section ValuationComparison

variable {v : Place K F} {w : Place K F'}

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.Place (eq_ord_of_addHom_of_nonneg_iff)
theorem neg_log_valuation_fiberCenter_eq_ord (hw : w.restrict F = v) {x : F'} (hx : x ≠ 0) :
    -log ((fiberCenter F' v hw).valuation F' x) = w.ord x := by
  refine eq_ord_of_addHom_of_nonneg_iff w
    (fun y => -log ((fiberCenter F' v hw).valuation F' y)) ?_ ?_ ?_ hx
  ·
    intro a b ha hb
    show -log ((fiberCenter F' v hw).valuation F' (a * b)) =
      -log ((fiberCenter F' v hw).valuation F' a) +
        -log ((fiberCenter F' v hw).valuation F' b)
    rw [map_mul, log_mul ((Valuation.ne_zero_iff _).mpr ha) ((Valuation.ne_zero_iff _).mpr hb)]
    ring
  ·
    obtain ⟨t, ht⟩ := (fiberCenter F' v hw).valuation_exists_uniformizer F'
    refine ⟨t, ?_, ?_⟩
    · intro h
      rw [h, _root_.map_zero] at ht
      exact exp_ne_zero ht.symm
    · show -log ((fiberCenter F' v hw).valuation F' t) = 1
      rw [ht, log_exp]
      ring
  ·
    intro y hy
    have hy0 : (fiberCenter F' v hw).valuation F' y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
    show 0 ≤ -log ((fiberCenter F' v hw).valuation F' y) ↔ y ∈ w.toValuationSubring
    have hmem : y ∈ w.toValuationSubring ↔ (fiberCenter F' v hw).valuation F' y ≤ 1 := by
      rw [toValuationSubring_eq_of_restrict_eq hw,
        HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
      exact Iff.rfl
    rw [hmem]
    constructor
    · intro h
      calc (fiberCenter F' v hw).valuation F' y
          = exp (log ((fiberCenter F' v hw).valuation F' y)) := (exp_log hy0).symm
        _ ≤ exp 0 := by rw [exp_le_exp]; omega
        _ = 1 := exp_zero
    · intro h
      have h1 : exp (log ((fiberCenter F' v hw).valuation F' y)) ≤ exp 0 := by
        rw [exp_log hy0, exp_zero]
        exact h
      rw [exp_le_exp] at h1
      omega

theorem le_ord_iff_mem_pow_fiberCenter (hw : w.restrict F = v)
    {c : integralClosureAt F' v} (hc : c ≠ 0) (n : ℕ) :
    (n : ℤ) ≤ w.ord (algebraMap (integralClosureAt F' v) F' c) ↔
      c ∈ (fiberCenter F' v hw).asIdeal ^ n := by
  have hcF : algebraMap (integralClosureAt F' v) F' c ≠ 0 := by
    simpa using (IsFractionRing.injective (integralClosureAt F' v) F').ne_iff.mpr hc
  rw [← neg_log_valuation_fiberCenter_eq_ord hw hcF,
    HeightOneSpectrum.valuation_of_algebraMap,
    ← HeightOneSpectrum.intValuation_le_pow_iff_mem]
  have h0 : (fiberCenter F' v hw).intValuation c ≠ 0 :=
    HeightOneSpectrum.intValuation_ne_zero _ c hc
  constructor
  · intro h
    calc (fiberCenter F' v hw).intValuation c
        = exp (log ((fiberCenter F' v hw).intValuation c)) := (exp_log h0).symm
      _ ≤ exp (-(n : ℤ)) := by rw [exp_le_exp]; omega
  · intro h
    have h1 : exp (log ((fiberCenter F' v hw).intValuation c)) ≤ exp (-(n : ℤ)) := by
      rw [exp_log h0]
      exact h
    rw [exp_le_exp] at h1
    omega

theorem ramificationIndex_eq_ramificationIdx_fiberCenter (hw : w.restrict F = v) :
    w.ramificationIndex F =
      (IsLocalRing.maximalIdeal v.toValuationSubring).ramificationIdx'
        (fiberCenter F' v hw).asIdeal := by

  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hπC : algebraMap v.toValuationSubring (integralClosureAt F' v) π ≠ 0 :=
    algebraMap_integralClosureAt_ne_zero hπ0

  have hmap : (IsLocalRing.maximalIdeal v.toValuationSubring).map
      (algebraMap v.toValuationSubring (integralClosureAt F' v))
        = Ideal.span {algebraMap v.toValuationSubring (integralClosureAt F' v) π} := by
    rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]

  have hord : w.ord (algebraMap (integralClosureAt F' v) F'
      (algebraMap v.toValuationSubring (integralClosureAt F' v) π))
        = w.ramificationIndex F := by
    rw [ord_algebraMap_integralClosureAt hw, ValuationSubring.algebraMap_apply,
      v.ord_coe_irreducible hπ, mul_one]

  refine (Ideal.ramificationIdx'_spec ?_ ?_).symm
  · rw [hmap, Ideal.span_singleton_le_iff_mem,
      ← le_ord_iff_mem_pow_fiberCenter hw hπC, hord]
  · rw [hmap, Ideal.span_singleton_le_iff_mem,
      ← le_ord_iff_mem_pow_fiberCenter hw hπC, hord]
    have : 0 < w.ramificationIndex F := w.ramificationIndex_pos
    push_cast
    omega

end ValuationComparison
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"

section ResidueComparison

variable {v : Place K F} {w : Place K F'}

def toValuationSubringOfRestrictEq (hw : w.restrict F = v) :
    integralClosureAt F' v →+* w.toValuationSubring :=
  (algebraMap (integralClosureAt F' v) F').codRestrict
    w.toValuationSubring.toSubring (forall_mem_of_restrict_eq hw)

def residueOfCenter (hw : w.restrict F = v) :
    integralClosureAt F' v →+* w.ResidueField :=
  (IsLocalRing.residue w.toValuationSubring).comp (toValuationSubringOfRestrictEq hw)

omit [FiniteDimensional F F'] in
theorem residueOfCenter_apply (hw : w.restrict F = v) (c : integralClosureAt F' v) :
    residueOfCenter hw c = IsLocalRing.residue w.toValuationSubring
      (toValuationSubringOfRestrictEq hw c) := rfl

theorem ker_residueOfCenter (hw : w.restrict F = v) :
    RingHom.ker (residueOfCenter hw) = (fiberCenter F' v hw).asIdeal := by
  ext c
  rw [RingHom.mem_ker, residueOfCenter_apply, IsLocalRing.residue_eq_zero_iff]
  exact Iff.rfl

theorem surjective_residueOfCenter (hw : w.restrict F = v) :
    Function.Surjective (residueOfCenter hw) := by
  classical
  intro y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y

  have hx : (x : F') ∈ HeightOneSpectrum.valuationSubringAtPrime F' (fiberCenter F' v hw) := by
    rw [← toValuationSubring_eq_of_restrict_eq hw]
    exact x.2
  obtain ⟨a, s, hs, hxas⟩ := hx

  have hsP : s ∉ (fiberCenter F' v hw).asIdeal := hs
  have hs0 : s ≠ 0 := fun h => hsP (h ▸ (fiberCenter F' v hw).asIdeal.zero_mem)
  have hsF : algebraMap (integralClosureAt F' v) F' s ≠ 0 := by
    simpa using (IsFractionRing.injective (integralClosureAt F' v) F').ne_iff.mpr hs0
  have hsord : w.ord (algebraMap (integralClosureAt F' v) F' s) = 0 := by
    have h1 : ¬ 0 < w.ord (algebraMap (integralClosureAt F' v) F' s) := by
      rw [← mem_fiberCenter_iff_ord_pos hw hs0]
      exact hsP
    have h2 : 0 ≤ w.ord (algebraMap (integralClosureAt F' v) F' s) :=
      w.ord_nonneg_of_mem (forall_mem_of_restrict_eq hw s)
    omega

  have hmax : (fiberCenter F' v hw).asIdeal.IsMaximal :=
    (fiberCenter F' v hw).isPrime.isMaximal (fiberCenter F' v hw).ne_bot
  obtain ⟨t, i, hi, hti⟩ := hmax.exists_inv hsP
  have hst : s * t - 1 ∈ (fiberCenter F' v hw).asIdeal := by
    have h1 : s * t - 1 = -i := by linear_combination hti
    rw [h1]
    exact neg_mem hi
  refine ⟨a * t, ?_⟩

  rw [residueOfCenter_apply, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]

  have hcoe : ((toValuationSubringOfRestrictEq hw (a * t) - x : w.toValuationSubring) : F')
      = algebraMap (integralClosureAt F' v) F' (a * t) - (x : F') := rfl
  rcases eq_or_ne (toValuationSubringOfRestrictEq hw (a * t) - x) 0 with hzero | hne
  · rw [hzero]
    exact (IsLocalRing.maximalIdeal w.toValuationSubring).zero_mem
  have hcoene : algebraMap (integralClosureAt F' v) F' (a * t) - (x : F') ≠ 0 := by
    intro h
    exact hne (by rwa [← hcoe, ZeroMemClass.coe_eq_zero] at h)

  have hfactor : algebraMap (integralClosureAt F' v) F' (a * t) - (x : F')
      = algebraMap (integralClosureAt F' v) F' (a * t * s - a)
          * (algebraMap (integralClosureAt F' v) F' s)⁻¹ := by
    rw [hxas, map_sub, map_mul (algebraMap (integralClosureAt F' v) F') (a * t) s,
      sub_mul, mul_assoc, mul_inv_cancel₀ hsF, mul_one]
  have hdiffC : a * t * s - a ≠ 0 := by
    intro h
    apply hcoene
    rw [hfactor, h, _root_.map_zero, zero_mul]
  have hdiffP : a * t * s - a ∈ (fiberCenter F' v hw).asIdeal := by
    have h1 : a * t * s - a = a * (s * t - 1) := by ring
    rw [h1]
    exact Ideal.mul_mem_left _ _ hst

  have hmem' : algebraMap (integralClosureAt F' v) F' (a * t) - (x : F')
      ∈ w.toValuationSubring := by
    rw [← hcoe]
    exact Subtype.coe_prop _
  rw [show (toValuationSubringOfRestrictEq hw (a * t) - x)
      = (⟨_, hmem'⟩ : w.toValuationSubring) from Subtype.ext hcoe,
    w.mem_maximalIdeal_iff_ord_pos hcoene hmem']
  rw [hfactor, w.ord_mul (by
      simpa using (IsFractionRing.injective (integralClosureAt F' v) F').ne_iff.mpr hdiffC)
    (inv_ne_zero hsF), w.ord_inv, hsord, _root_.neg_zero, add_zero]
  exact (mem_fiberCenter_iff_ord_pos hw hdiffC).mp hdiffP

def residueFieldEquivQuotientCenter (hw : w.restrict F = v) :
    integralClosureAt F' v ⧸ (fiberCenter F' v hw).asIdeal ≃+* w.ResidueField :=
  (Ideal.quotEquivOfEq (ker_residueOfCenter hw).symm).trans
    ((residueOfCenter hw).quotientKerEquivOfSurjective (surjective_residueOfCenter hw))

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.Place (placeCongrEquiv)
def restrictResidueFieldEquiv (hw : w.restrict F = v) :
    (w.restrict F).ResidueField ≃+* IsLocalRing.ResidueField v.toValuationSubring :=
  IsLocalRing.ResidueField.mapEquiv (placeCongrEquiv hw)

theorem inertiaDeg_eq_inertiaDeg_fiberCenter (hw : w.restrict F = v) :
    w.inertiaDeg F =
      (IsLocalRing.maximalIdeal v.toValuationSubring).inertiaDeg'
        (fiberCenter F' v hw).asIdeal := by
  have := fiberCenter_liesOver hw
  rw [Ideal.inertiaDeg'_algebraMap]
  show Module.finrank (w.restrict F).ResidueField w.ResidueField = _
  refine Algebra.finrank_eq_of_equiv_equiv (restrictResidueFieldEquiv hw)
    (residueFieldEquivQuotientCenter hw).symm ?_

  ext a
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe]

  apply (residueFieldEquivQuotientCenter hw).injective
  rw [RingEquiv.apply_symm_apply]

  show IsLocalRing.residue w.toValuationSubring
      (toValuationSubringOfRestrictEq hw
        (algebraMap v.toValuationSubring (integralClosureAt F' v) (placeCongrEquiv hw a)))
    = IsLocalRing.residue w.toValuationSubring (restrictInclusion F w a)

  refine congrArg _ (Subtype.ext ?_)
  show algebraMap (integralClosureAt F' v) F'
      (algebraMap v.toValuationSubring (integralClosureAt F' v) (placeCongrEquiv hw a))
    = algebraMap F F' (a : F)
  rw [← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply v.toValuationSubring F F']
  rfl

end ResidueComparison
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"

section Assembly

variable (v : Place K F)

theorem sum_ramificationIndex_mul_inertiaDeg [HasPrincipalDivisors K F'] :
    ∑ w ∈ v.fiber F', (w.ramificationIndex F : ℤ) * (w.inertiaDeg F : ℤ)
      = (Module.finrank F F' : ℤ) := by
  classical
  have hkey := Ideal.sum_ramification_inertia (integralClosureAt F' v) F F'
    (p := IsLocalRing.maximalIdeal v.toValuationSubring) (maximalIdeal_ne_bot v)
  rw [← hkey]
  push_cast
  refine Finset.sum_bij
    (fun w hw => (fiberCenter F' v (Place.mem_fiber.mp hw)).asIdeal) ?_ ?_ ?_ ?_
  ·
    intro w hw
    rw [IsDedekindDomain.mem_primesOverFinset_iff (maximalIdeal_ne_bot v)]
    exact ⟨(fiberCenter F' v (Place.mem_fiber.mp hw)).isPrime,
      fiberCenter_liesOver (Place.mem_fiber.mp hw)⟩
  ·
    intro w hw w' hw' h
    exact eq_of_fiberCenter_eq (Place.mem_fiber.mp hw) (Place.mem_fiber.mp hw')
      (HeightOneSpectrum.ext h)
  ·
    intro P hP
    rw [IsDedekindDomain.mem_primesOverFinset_iff (maximalIdeal_ne_bot v)] at hP
    obtain ⟨hP1, hP2⟩ := hP
    have hPne : P ≠ ⊥ := by
      intro h
      apply maximalIdeal_ne_bot v
      have h2 := hP2.over
      rw [h, Ideal.under_def, Ideal.comap_bot_of_injective _
        (algebraMap_integralClosureAt_injective v)] at h2
      exact h2
    refine ⟨placeOfPrime ⟨P, hP1, hPne⟩,
      Place.mem_fiber.mpr (restrict_placeOfPrime ⟨P, hP1, hPne⟩), ?_⟩
    exact congrArg HeightOneSpectrum.asIdeal
      (fiberCenter_placeOfPrime (⟨P, hP1, hPne⟩ :
        HeightOneSpectrum (integralClosureAt F' v)))
  ·
    intro w hw
    rw [ramificationIndex_eq_ramificationIdx_fiberCenter (Place.mem_fiber.mp hw),
      inertiaDeg_eq_inertiaDeg_fiberCenter (Place.mem_fiber.mp hw)]

end Assembly
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"

end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing"
p2m_open_scoped "Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod"
p2m_open "AlgebraicCurve.Place"

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

private theorem _root_.AlgebraicCurve.Place.isUnit_algebraMap {c : K} (hc : c ≠ 0) :
    IsUnit (algebraMap K v.toValuationSubring c) :=
  (isUnit_iff_ne_zero.mpr hc).map _

p2m_export "AlgebraicCurve.Place" "isUnit_algebraMap"
end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

namespace RationalFunctionField

variable {K : Type*} [Field K]

section PlaceInftyOrd

variable [DecidableEq (RatFunc K)]

theorem ord_placeInfty {f : RatFunc K} (hf : f ≠ 0) :
    (placeInfty K).ord f = -f.intDegree :=
  _root_.FermatProofs.S_AlgebraicCurve_RationalFunctionField_ord_placeInfty.solution hf

theorem ord_placeInfty_algebraMap {q : K[X]} (hq : q ≠ 0) :
    (placeInfty K).ord (algebraMap K[X] (RatFunc K) q) = -(q.natDegree : ℤ) := by
  rw [ord_placeInfty (RatFunc.algebraMap_ne_zero hq), RatFunc.intDegree_polynomial]

end PlaceInftyOrd
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

section IrreducibleDivisor

variable [DecidableEq (RatFunc K)]

theorem single_add_single_apply_eq_ord {p : K[X]} (hp : Irreducible p)
    (v : Place K (RatFunc K)) :
    (Finsupp.single (finitePlace K hp) (1 : ℤ)
        + Finsupp.single (placeInfty K) (-(p.natDegree : ℤ))) v
      = v.ord (algebraMap K[X] (RatFunc K) p) :=
  _root_.FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.RationalFunctionField.single_add_single_apply_eq_ord hp v

theorem degree_single_add_single {p : K[X]} (hp : Irreducible p) :
    Divisor.degree (Finsupp.single (finitePlace K hp) (1 : ℤ)
        + Finsupp.single (placeInfty K) (-(p.natDegree : ℤ))) = 0 :=
  _root_.FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.RationalFunctionField.degree_single_add_single hp

end IrreducibleDivisor
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

open FermatProofs.S_AlgebraicCurve_RationalFunctionField_finite_setOf_ord_ne_zero.AlgebraicCurve.RationalFunctionField (rowMain)
def principalDivisor {f : RatFunc K} (hf : f ≠ 0) : Divisor K (RatFunc K) :=
  ⟨(rowMain hf).toFinset, fun v => v.ord f, fun v => by
    simp [Set.Finite.mem_toFinset]⟩

@[scoped simp]
theorem principalDivisor_apply {f : RatFunc K} (hf : f ≠ 0) (v : Place K (RatFunc K)) :
    principalDivisor hf v = v.ord f := rfl

open FermatProofs.S_AlgebraicCurve_isCurveOver_ratFunc.AlgebraicCurve.RationalFunctionField (degree_eq_zero_of_forall_eq_ord)
theorem degree_principalDivisor {f : RatFunc K} (hf : f ≠ 0) :
    Divisor.degree (principalDivisor hf) = 0 :=
  degree_eq_zero_of_forall_eq_ord (principalDivisor hf) fun _ => rfl

scoped instance instHasPrincipalDivisors : HasPrincipalDivisors K (RatFunc K) where
  exists_divisor _ hf := ⟨principalDivisor hf, fun _ => rfl, degree_principalDivisor hf⟩

end RationalFunctionField
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

section
section

noncomputable section

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

namespace Divisor
p2m_open "AlgebraicCurve.Divisor"

section Pullback

variable {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [Algebra.IsIntegral F F']

theorem degree_eq_sum_support (D : Divisor K F) :
    degree D = ∑ v ∈ D.support, D v * (v.deg : ℤ) := by
  rw [degree, Finsupp.liftAddHom_apply, Finsupp.sum]
  rfl

end Pullback
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

section Galois

variable {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']

private theorem _root_.AlgebraicCurve.Place.ord_prod {ι : Type*} (v : Place K F') (s : Finset ι)
    (g : ι → F') (hg : ∀ i ∈ s, g i ≠ 0) :
    v.ord (∏ i ∈ s, g i) = ∑ i ∈ s, v.ord (g i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons,
      v.ord_mul (hg i (Finset.mem_cons_self i s))
        (Finset.prod_ne_zero_iff.mpr fun j hj => hg j (Finset.mem_cons_of_mem hj)),
      ih fun j hj => hg j (Finset.mem_cons_of_mem hj)]

p2m_alias "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place.ord_prod" "AlgebraicCurve.Place.ord_prod"
variable [FiniteDimensional F F']

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (RamificationInertiaIdentity)
open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.Divisor (degree_eq_finrank_mul_of_forall_eq_ord_algebraMap sum_smul_apply_eq_ord_prod)
theorem degree_eq_zero_of_isGalois [IsGalois F F'] [HasPrincipalDivisors K F]
    (H : RamificationInertiaIdentity K F F')
    {f : F'} {D : Divisor K F'} (hD : ∀ w : Place K F', D w = w.ord f) :
    degree D = 0 := by
  classical

  rcases eq_or_ne f 0 with rfl | hf
  · have : D = 0 := Finsupp.ext fun w => by simpa using hD w
    rw [this, _root_.map_zero]

  set E : Divisor K F' := ∑ σ : F' ≃ₐ[F] F', (AlgEquiv.restrictScalars K σ) • D with hE

  have hEord : ∀ w : Place K F', E w = w.ord (algebraMap F F' (Algebra.norm F f)) := by
    intro w
    rw [hE, sum_smul_apply_eq_ord_prod hf hD w, Algebra.norm_eq_prod_automorphisms F f]

  have hnorm : Algebra.norm F f ≠ 0 := (Algebra.norm_ne_zero_iff (R := F)).mpr hf
  obtain ⟨D₀, hD₀, hD₀deg⟩ := HasPrincipalDivisors.exists_divisor (K := K)
    (Algebra.norm F f) hnorm

  have hEdeg : degree E = 0 := by
    rw [degree_eq_finrank_mul_of_forall_eq_ord_algebraMap H hEord hD₀, hD₀deg, mul_zero]

  have hEdeg' : degree E = (Module.finrank F F' : ℤ) * degree D := by
    rw [hE, map_sum]
    simp only [degree_smul]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    exact_mod_cast (Nat.card_eq_fintype_card (α := F' ≃ₐ[F] F')).symm.trans
      (IsGalois.card_aut_eq_finrank F F')

  have hpos : (0 : ℤ) < (Module.finrank F F' : ℤ) := by
    exact_mod_cast Module.finrank_pos (R := F) (M := F')
  rw [hEdeg] at hEdeg'
  exact (mul_eq_zero.mp hEdeg'.symm).resolve_left hpos.ne'

end Galois
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end Divisor
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

namespace RationalFunctionField

variable {K : Type*} [Field K] {F' : Type*} [Field F'] [Algebra K F']
  [Algebra (RatFunc K) F'] [IsScalarTower K (RatFunc K) F']
  [FiniteDimensional (RatFunc K) F'] [Algebra.IsSeparable (RatFunc K) F']

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (RamificationInertiaIdentity)
theorem degree_eq_zero_of_forall_eq_ord_of_isGalois [IsGalois (RatFunc K) F']
    (H : RamificationInertiaIdentity K (RatFunc K) F')
    {f : F'} {D : Divisor K F'} (hD : ∀ w : Place K F', D w = w.ord f) :
    Divisor.degree D = 0 :=
  Divisor.degree_eq_zero_of_isGalois H hD

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.RationalFunctionField (principalDivisorOf)
theorem hasPrincipalDivisors_of_isGalois [IsGalois (RatFunc K) F']
    (H : RamificationInertiaIdentity K (RatFunc K) F') :
    HasPrincipalDivisors K F' where
  exists_divisor _ hf :=
    ⟨principalDivisorOf hf, fun _ => rfl,
      degree_eq_zero_of_forall_eq_ord_of_isGalois H fun _ => rfl⟩

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end RationalFunctionField
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

section
section

@[expose] public section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod"
p2m_open "AlgebraicCurve.Place"

attribute [local instance 0] valuationSubringAlgebra

variable {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [FiniteDimensional F F'] [Algebra.IsSeparable F F']

theorem sum_ramificationIndex_mul_inertiaDeg_of_forall_mem_iff
    (v : Place K F) (s : Finset (Place K F'))
    (hs : ∀ w : Place K F', w ∈ s ↔ w.restrict F = v) :
    ∑ w ∈ s, (w.ramificationIndex F : ℤ) * (w.inertiaDeg F : ℤ)
      = (Module.finrank F F' : ℤ) := by
  classical
  have hkey := Ideal.sum_ramification_inertia (integralClosureAt F' v) F F'
    (p := IsLocalRing.maximalIdeal v.toValuationSubring) (maximalIdeal_ne_bot v)
  rw [← hkey]
  push_cast
  refine Finset.sum_bij
    (fun w hw => (fiberCenter F' v ((hs w).mp hw)).asIdeal) ?_ ?_ ?_ ?_
  ·
    intro w hw
    rw [IsDedekindDomain.mem_primesOverFinset_iff (maximalIdeal_ne_bot v)]
    exact ⟨(fiberCenter F' v ((hs w).mp hw)).isPrime,
      fiberCenter_liesOver ((hs w).mp hw)⟩
  ·
    intro w hw w' hw' h
    exact eq_of_fiberCenter_eq ((hs w).mp hw) ((hs w').mp hw')
      (HeightOneSpectrum.ext h)
  ·
    intro P hP
    rw [IsDedekindDomain.mem_primesOverFinset_iff (maximalIdeal_ne_bot v)] at hP
    obtain ⟨hP1, hP2⟩ := hP
    have hPne : P ≠ ⊥ := by
      intro h
      apply maximalIdeal_ne_bot v
      have h2 := hP2.over
      rw [h, Ideal.under_def, Ideal.comap_bot_of_injective _
        (algebraMap_integralClosureAt_injective v)] at h2
      exact h2
    refine ⟨placeOfPrime ⟨P, hP1, hPne⟩,
      (hs _).mpr (restrict_placeOfPrime ⟨P, hP1, hPne⟩), ?_⟩
    exact congrArg HeightOneSpectrum.asIdeal
      (fiberCenter_placeOfPrime (⟨P, hP1, hPne⟩ :
        HeightOneSpectrum (integralClosureAt F' v)))
  ·
    intro w hw
    rw [ramificationIndex_eq_ramificationIdx_fiberCenter ((hs w).mp hw),
      inertiaDeg_eq_inertiaDeg_fiberCenter ((hs w).mp hw)]

theorem sum_ramificationIndex_mul_deg_of_forall_mem_iff
    (v : Place K F) (s : Finset (Place K F'))
    (hs : ∀ w : Place K F', w ∈ s ↔ w.restrict F = v) :
    ∑ w ∈ s, (w.ramificationIndex F : ℤ) * (w.deg : ℤ)
      = (Module.finrank F F' : ℤ) * (v.deg : ℤ) := by
  have hsum := sum_ramificationIndex_mul_inertiaDeg_of_forall_mem_iff v s hs
  calc ∑ w ∈ s, (w.ramificationIndex F : ℤ) * (w.deg : ℤ)
      = ∑ w ∈ s, (v.deg : ℤ) * ((w.ramificationIndex F : ℤ) * (w.inertiaDeg F : ℤ)) := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have hdeg : (w.restrict F).deg * w.inertiaDeg F = w.deg :=
          deg_restrict_mul_inertiaDeg (K := K) (F := F) (w := w)
        rw [(hs w).mp hw] at hdeg
        rw [← hdeg]
        push_cast
        ring
    _ = (v.deg : ℤ) * ∑ w ∈ s, (w.ramificationIndex F : ℤ) * (w.inertiaDeg F : ℤ) := by
        rw [Finset.mul_sum]
    _ = (Module.finrank F F' : ℤ) * (v.deg : ℤ) := by rw [hsum]; ring

end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (RamificationInertiaIdentity)
theorem ramificationInertiaIdentity_of_finiteDimensional
    (K F F' : Type*) [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F'] :
    RamificationInertiaIdentity K F F' := fun v s hs =>
  Place.sum_ramificationIndex_mul_deg_of_forall_mem_iff v s hs

namespace RationalFunctionField

variable {K : Type*} [Field K] {F' : Type*} [Field F'] [Algebra K F']
  [Algebra (RatFunc K) F'] [IsScalarTower K (RatFunc K) F']
  [FiniteDimensional (RatFunc K) F'] [Algebra.IsSeparable (RatFunc K) F']

attribute [local instance] FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.RationalFunctionField.instHasPrincipalDivisorsOfIsGalois

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end RationalFunctionField
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

section
section

noncomputable section

p2m_open "Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain"

p2m_open_scoped "Polynomial.Bivariate FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial.Bivariate"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod"
p2m_open "AlgebraicCurve.Place AlgebraicCurve"

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

p2m_export "AlgebraicCurve.Place" "ord_add_eq_min"
end AlgebraicCurve.Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

namespace WeierstrassCurve
p2m_export "WeierstrassCurve" "Affine map mk isIntegral_iff IsIntegral baseChange j"
namespace Affine
p2m_export "WeierstrassCurve.Affine" "CoordinateRing map baseChange FunctionField"
p2m_open "WeierstrassCurve.Affine WeierstrassCurve"

p2m_open "WeierstrassCurve.Affine.CoordinateRing AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"

variable {F : Type*} [Field F] {W : Affine F}

variable (v : AlgebraicCurve.Place F W.FunctionField)

end WeierstrassCurve.Affine
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

section
section

set_option synthInstance.maxHeartbeats 3200000
set_option maxHeartbeats 6400000

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero MonoidWithZeroHom FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.MonoidWithZeroHom"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod"
p2m_open "AlgebraicCurve.Place AlgebraicCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end AlgebraicCurve.Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

section
section

set_option synthInstance.maxHeartbeats 3200000
set_option maxHeartbeats 6400000

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero MonoidWithZeroHom FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.MonoidWithZeroHom"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod"
p2m_open "AlgebraicCurve.Place AlgebraicCurve"

section IntegerComap

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

theorem placeCompletionIntegersComap_mem_maximalIdeal
    {x : (W.restrict F).adicCompletionIntegers}
    (hx : x ∈ maximalIdeal (W.restrict F).adicCompletionIntegers) :
    placeCompletionIntegersComap F W x ∈ maximalIdeal W.adicCompletionIntegers := by
  have hrpos := W.ramificationIndex_pos (F := F)
  rw [show maximalIdeal (W.restrict F).adicCompletionIntegers
      = (W.restrict F).heightOneSpectrum.completionIdeal F from rfl,
    HeightOneSpectrum.mem_completionIdeal_iff] at hx
  rw [show maximalIdeal W.adicCompletionIntegers
      = W.heightOneSpectrum.completionIdeal F' from rfl,
    HeightOneSpectrum.mem_completionIdeal_iff, placeCompletionIntegersComap_coe,
    valued_adicCompletionComap]
  calc Valued.v (x : (W.restrict F).adicCompletion) ^ W.ramificationIndex F
      < 1 ^ W.ramificationIndex F := pow_lt_pow_left₀ hx (WithZero.zero_le _) hrpos.ne'
    _ = 1 := one_pow _

scoped instance isLocalHom_placeCompletionIntegersComap :
    IsLocalHom (placeCompletionIntegersComap F W) where
  map_nonunit x hx := by
    by_contra hnu
    exact (IsLocalRing.notMem_maximalIdeal.mpr hx)
      (placeCompletionIntegersComap_mem_maximalIdeal F W
        ((IsLocalRing.mem_maximalIdeal x).mpr hnu))

end IntegerComap
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end AlgebraicCurve.Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing"
p2m_open_scoped "Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod"
p2m_open "AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

namespace RationalFunctionField

variable (K : Type*) [Field K]

attribute [local instance] FermatProofs.S_AlgebraicCurve_isCurveOver_ratFunc.AlgebraicCurve.RationalFunctionField.instFiniteResidueOfHeightOneSpectrum

open FermatProofs.S_AlgebraicCurve_isCurveOver_ratFunc.AlgebraicCurve (Place.finiteResidue_of_deg_pos)
scoped instance instFiniteResiduePlaceInfty [DecidableEq (RatFunc K)] :
    (placeInfty K).FiniteResidue :=
  Place.finiteResidue_of_deg_pos _ (by rw [deg_placeInfty K]; exact one_pos)

attribute [local instance] FermatProofs.S_AlgebraicCurve_isCurveOver_ratFunc.AlgebraicCurve.RationalFunctionField.instFiniteResidue

end RationalFunctionField
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod"
p2m_open "AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

section
section

set_option synthInstance.maxHeartbeats 3200000
set_option maxHeartbeats 6400000

noncomputable section

p2m_open "Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod"
p2m_open "AlgebraicCurve.Place AlgebraicCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

section IntegralClosure

p2m_open_scoped "Valued FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Valued NNReal FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.NNReal WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero"

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

open FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place (isIntegral_adicCompletionIntegers_of_algebraic)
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
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end AlgebraicCurve.Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

section
section

set_option synthInstance.maxHeartbeats 3200000
set_option maxHeartbeats 6400000

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain.HeightOneSpectrum IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero"

p2m_open_scoped "Valued FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Valued WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod"
p2m_open "AlgebraicCurve.Place AlgebraicCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

section ResidueCompletion

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (V : Place K F)

def residueFieldEquivAdicCompletionResidue :
    V.ResidueField ≃+* IsLocalRing.ResidueField V.adicCompletionIntegers :=
  ResidueFieldEquivCompletionResidueField F V.heightOneSpectrum

end ResidueCompletion
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end AlgebraicCurve.Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

section
section

noncomputable section

p2m_open "KaehlerDifferential FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.KaehlerDifferential"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

namespace IsCurveOver
p2m_export "AlgebraicCurve.IsCurveOver" "instFiniteResidue mk finiteResidue"
p2m_open "AlgebraicCurve.IsCurveOver"

variable {K F}

end IsCurveOver
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod"
p2m_open "AlgebraicCurve.Place"

variable {K F}
variable (v : Place K F)

end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

variable {K F}

variable (K F)

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

namespace ModularCurve
p2m_open "ModularCurve"

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"

end ModularCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

namespace ModularCurve
p2m_open "ModularCurve"

end ModularCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

section
section

noncomputable section

p2m_open "Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing IntermediateField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IntermediateField"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod"
p2m_open "AlgebraicCurve.Place AlgebraicCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end AlgebraicCurve.Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

namespace ModularCurve
p2m_open "ModularCurve"

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

attribute [local instance 0] AlgebraicCurve.Place.valuationSubringAlgebra

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end ModularCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero Module FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Module IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing Module.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod"
p2m_open "AlgebraicCurve.Place"

variable (v : Place K F)

end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod"
p2m_open "AlgebraicCurve.Place"

variable (v : Place K F)

private theorem _root_.AlgebraicCurve.Place.subsingleton_canonicalLocalResidueDataK_of_surj
    (hsurj : Function.Surjective (algebraMap K v.ResidueField)) :
    Subsingleton v.CanonicalLocalResidueDataK := by
  constructor
  intro R₁ R₂
  have hres : R₁.res = R₂.res := by
    ext f
    obtain ⟨n, hn⟩ := v.exists_mem_poleSubmodule f
    exact v.canonicalLocalResidueDataK_agree_on_poleSubmodule_of_surj hsurj R₁ R₂ n hn
  obtain ⟨⟨r₁, h₁a, h₁b⟩, h₁c⟩ := R₁
  obtain ⟨⟨r₂, h₂a, h₂b⟩, h₂c⟩ := R₂
  congr 2

p2m_export "AlgebraicCurve.Place" "subsingleton_canonicalLocalResidueDataK_of_surj"
end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero Module FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Module IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing Module.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

section FiberReindex

variable {K E F : Type*} [Field K] [Field E] [Field F]
variable [Algebra K E] [Algebra K F] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F] [HasPrincipalDivisors K F]

variable {M : Type*} [AddCommMonoid M]

theorem finsum_place_eq_finsum_fiber_sum (g : Place K F → M)
    (hg : (Function.support g).Finite) :
    ∑ᶠ w, g w = ∑ᶠ v : Place K E, ∑ w ∈ v.fiber F, g w := by
  classical
  set S := hg.toFinset with hS
  set T := S.image (fun w => w.restrict E) with hT

  rw [finsum_eq_finsetSum_of_support_subset g
    (s := S) (fun w hw => (hS ▸ hg.mem_toFinset.mpr hw))]

  have hsup : Function.support (fun v : Place K E => ∑ w ∈ v.fiber F, g w) ⊆ ↑T := by
    intro v hv
    simp only [Function.mem_support] at hv
    obtain ⟨w, hwfib, hwne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    exact Finset.mem_coe.mpr (hT ▸ Finset.mem_image.mpr
      ⟨w, hS ▸ hg.mem_toFinset.mpr hwne, Place.mem_fiber.mp hwfib⟩)
  rw [finsum_eq_finsetSum_of_support_subset _ hsup]

  have exists_place_above₆ : ∀ v ∈ T, ∑ w ∈ v.fiber F, g w
      = ∑ w ∈ S with w.restrict E = v, g w := by
    intro v _
    refine (Finset.sum_subset ?_ ?_).symm
    · intro w hw
      exact Place.mem_fiber.mpr (Finset.mem_filter.mp hw).2
    · intro w hwfib hwfilt

      by_contra hgw
      exact hwfilt (Finset.mem_filter.mpr
        ⟨hS ▸ hg.mem_toFinset.mpr hgw, Place.mem_fiber.mp hwfib⟩)
  rw [Finset.sum_congr rfl exists_place_above₆]

  exact (Finset.sum_fiberwise_of_maps_to
    (fun w hw => hT ▸ Finset.mem_image.mpr ⟨w, hw, rfl⟩) g).symm

end FiberReindex
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

section
section

noncomputable section

p2m_open "Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod"
p2m_open "AlgebraicCurve.Place"

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

namespace RationalFunctionField

variable (K : Type*) [Field K]

section PlaceInfty

variable [DecidableEq (RatFunc K)]

theorem ord_placeInfty_eq_zero_of_intDegree_eq_zero {f : RatFunc K} (hf : f ≠ 0)
    (h : f.intDegree = 0) : (placeInfty K).ord f = 0 :=
  _root_.FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.RationalFunctionField.ord_placeInfty_eq_zero_of_intDegree_eq_zero K hf h

theorem ord_placeInfty_eq_intDegree_mul {f : RatFunc K} (hf : f ≠ 0) :
    (placeInfty K).ord f = f.intDegree * (placeInfty K).ord (RatFunc.X) :=
  _root_.FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.RationalFunctionField.ord_placeInfty_eq_intDegree_mul K hf

theorem ord_placeInfty_X : (placeInfty K).ord (RatFunc.X : RatFunc K) = -1 :=
  _root_.FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.RationalFunctionField.ord_placeInfty_X K

end PlaceInfty
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end RationalFunctionField
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod"
p2m_open "AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

namespace Pic0
p2m_open "AlgebraicCurve.Pic0"

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (e : F ≃+* F') (he : ∀ a : K, e (algebraMap K F a) = algebraMap K F' a)
include e he

end Pic0
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

namespace ModularCurve
p2m_open "ModularCurve"

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve IntermediateField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IntermediateField"

end ModularCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

section
section

noncomputable section

p2m_open "KaehlerDifferential FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.KaehlerDifferential"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

variable {K F}

namespace IsCurveOver p2m_export "AlgebraicCurve.IsCurveOver" "mk finiteResidue" end IsCurveOver
namespace RationalFunctionField

variable (K : Type*) [Field K]

end RationalFunctionField
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

variable (K F)

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

section
section

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

noncomputable section

p2m_open "Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial IntermediateField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IntermediateField AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

variable {K : Type*} [Field K]

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

namespace ModularCurve
p2m_open "ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

section Corollaries

variable (K : Type*) [Field K]

attribute [local instance] FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.RationalFunctionField.instHasPrincipalDivisorsOfIsGalois
open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (RationalFunctionField.instHasPrincipalDivisorsOfIsGalois)
scoped instance instHasPrincipalDivisorsRatFuncSelf : HasPrincipalDivisors K (RatFunc K) :=
  RationalFunctionField.instHasPrincipalDivisorsOfIsGalois

end Corollaries
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place"

end ModularCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

noncomputable section

p2m_open "IntermediateField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IntermediateField AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial TensorProduct FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.TensorProduct Module FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Module"

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

variable (K : Type*) [Field K]

attribute [local instance] FermatProofs.S_AlgebraicCurve_isCurveOver_ratFunc.AlgebraicCurve.instFormallyEtalePolynomialRatFunc

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (RationalFunctionField.isCurveOver_of_kaehlerRankOne kaehlerRankOne_ratFunc)
scoped instance instIsCurveOverRatFunc : IsCurveOver K (RatFunc K) :=
  RationalFunctionField.isCurveOver_of_kaehlerRankOne K (kaehlerRankOne_ratFunc K)

variable {F : Type*} [Field F] [Algebra K F]

variable {K}

variable (K F)

variable {K F}

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

namespace ModularCurve
p2m_open "ModularCurve"

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve"

variable (K : Type*) [Field K] (N : ℕ) [NeZero N]

end ModularCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero Module FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Module IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing Module.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod"
p2m_open "AlgebraicCurve.Place"

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

@[scoped simp]
private theorem _root_.AlgebraicCurve.Place.mem_regularSubmodule (w : Place K F) (ωF : Ω[F⁄K]) (f : F) :
    f ∈ w.regularSubmodule ωF ↔ f * w.differentialCoeff ωF ∈ w.toValuationSubring := Iff.rfl

p2m_export "AlgebraicCurve.Place" "mem_regularSubmodule"
end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero Module FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Module IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing Module.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod"
p2m_open "AlgebraicCurve.Place"

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private def _root_.AlgebraicCurve.Place.regularPoleSubmodule (w : Place K F) (ωF : Ω[F⁄K]) (n : ℕ) : Submodule K F :=
  (w.poleSubmodule n).comap (LinearMap.mulRight K (w.differentialCoeff ωF))

p2m_export "AlgebraicCurve.Place" "regularPoleSubmodule"
@[scoped simp]
private theorem _root_.AlgebraicCurve.Place.mem_regularPoleSubmodule (w : Place K F) (ωF : Ω[F⁄K]) (n : ℕ) (f : F) :
    f ∈ w.regularPoleSubmodule ωF n
      ↔ w.uniformizer ^ n * (f * w.differentialCoeff ωF) ∈ w.toValuationSubring := Iff.rfl

p2m_export "AlgebraicCurve.Place" "mem_regularPoleSubmodule"
theorem regularPoleSubmodule_zero (w : Place K F) (ωF : Ω[F⁄K]) :
    w.regularPoleSubmodule ωF 0 = w.regularSubmodule ωF := by
  ext f
  simp only [mem_regularPoleSubmodule, pow_zero, one_mul, mem_regularSubmodule]

private theorem _root_.AlgebraicCurve.Place.regularPoleSubmodule_mono (w : Place K F) (ωF : Ω[F⁄K]) :
    Monotone (w.regularPoleSubmodule ωF) :=
  fun _ _ hmn => Submodule.comap_mono (w.poleSubmodule_mono hmn)

p2m_export "AlgebraicCurve.Place" "regularPoleSubmodule_mono"
private theorem _root_.AlgebraicCurve.Place.iSup_regularPoleSubmodule_eq_top (w : Place K F) (ωF : Ω[F⁄K]) :
    ⨆ n, w.regularPoleSubmodule ωF n = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have hmem : f * w.differentialCoeff ωF ∈ ⨆ n, w.poleSubmodule n :=
    w.iSup_poleSubmodule_eq_top ▸ Submodule.mem_top
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _
    (Monotone.directed_le w.poleSubmodule_mono)).mp hmem
  exact Submodule.mem_iSup_of_mem n hn

p2m_export "AlgebraicCurve.Place" "iSup_regularPoleSubmodule_eq_top"
private theorem _root_.AlgebraicCurve.Place.exists_mem_regularPoleSubmodule (w : Place K F) (ωF : Ω[F⁄K]) (f : F) :
    ∃ n, f ∈ w.regularPoleSubmodule ωF n := by
  have h : f ∈ ⨆ n, w.regularPoleSubmodule ωF n :=
    (w.iSup_regularPoleSubmodule_eq_top ωF) ▸ Submodule.mem_top
  exact (Submodule.mem_iSup_of_directed _
    (Monotone.directed_le (w.regularPoleSubmodule_mono ωF))).mp h

p2m_export "AlgebraicCurve.Place" "exists_mem_regularPoleSubmodule"
end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod"
p2m_open "AlgebraicCurve.Place"

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero Module FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Module IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing Module.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

p2m_open_scoped "Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial"
p2m_open "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField"

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]

theorem ord_placeInfty_X_inv : (RationalFunctionField.placeInfty K).ord (RatFunc.X : RatFunc K)⁻¹ = 1 := by
  rw [(RationalFunctionField.placeInfty K).ord_inv, ord_placeInfty_X, neg_neg]

theorem ord_placeInfty_X_pow (n : ℕ) :
    (RationalFunctionField.placeInfty K).ord ((RatFunc.X : RatFunc K) ^ n) = -(n : ℤ) :=
  _root_.FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.ord_placeInfty_X_pow K n

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section DifferentialCoeff

variable [∀ v : Place K (RatFunc K), v.DCoordGenerates] [Nontrivial Ω[(RatFunc K)⁄K]]

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (D_ratFuncX_eq_neg_X_sq_smul_D_inv)
theorem differentialCoeff_placeInfty_D_X_eq :
    (RationalFunctionField.placeInfty K).differentialCoeff (KaehlerDifferential.D K (RatFunc K) RatFunc.X)
      = (-(RatFunc.X : RatFunc K) ^ 2) *
          (RationalFunctionField.placeInfty K).differentialCoeff
            (KaehlerDifferential.D K (RatFunc K) (RatFunc.X : RatFunc K)⁻¹) := by
  rw [D_ratFuncX_eq_neg_X_sq_smul_D_inv, (RationalFunctionField.placeInfty K).differentialCoeff_smul]

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (OrdDifferentialWellDefined)
theorem ord_differentialCoeff_placeInfty_D_X_inv_eq_zero
    (hwd : OrdDifferentialWellDefined K (RatFunc K)) :
    (RationalFunctionField.placeInfty K).ord
        ((RationalFunctionField.placeInfty K).differentialCoeff
          (KaehlerDifferential.D K (RatFunc K) (RatFunc.X : RatFunc K)⁻¹)) = 0 :=
  _root_.FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.ord_differentialCoeff_placeInfty_D_X_inv_eq_zero K hwd

end DifferentialCoeff
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section OrdDifferential

variable [∀ v : Place K (RatFunc K), v.DCoordGenerates] [Nontrivial Ω[(RatFunc K)⁄K]]

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (OrdDifferentialWellDefined)
theorem ordDifferential_placeInfty_D_ratFuncX
    (hwd : OrdDifferentialWellDefined K (RatFunc K)) :
    (RationalFunctionField.placeInfty K).ordDifferential
        (KaehlerDifferential.D K (RatFunc K) (RatFunc.X : RatFunc K)) = -2 :=
  _root_.FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.ordDifferential_placeInfty_D_ratFuncX K hwd

end OrdDifferential
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero Module FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Module IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing Module.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

p2m_open_scoped "Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial"

p2m_open "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField"

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]

variable (K)

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section UnitFinite

variable [HasCanonicalLocalResidueKStar K (RatFunc K)] [HasCanonicalDivisor (K := K) (F := RatFunc K)]
variable [∀ v : Place K (RatFunc K), v.DCoordGenerates] [Nontrivial Ω[(RatFunc K)⁄K]]
variable [HasPrincipalDivisors K (RatFunc K)]

def P1DifferentialCoeffUnitFinite {ω₀ : Ω[(RatFunc K)⁄K]} (_hω₀ : ω₀ ≠ 0) : Prop :=
  ∀ v : Place K (RatFunc K), v ≠ RationalFunctionField.placeInfty K → v.ord (v.differentialCoeff ω₀) = 0

variable {K}

end UnitFinite
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero Module FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Module IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing Module.IsLocalRing KaehlerDifferential FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.KaehlerDifferential Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

p2m_open_scoped "Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial"

p2m_open "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField"

variable (K : Type*) [Field K]

variable {K}

section NumDenom

variable {w : HeightOneSpectrum K[X]}

local notation "v" => Place.ofHeightOneSpectrum (K := K) (F := RatFunc K) w

end NumDenom
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section PerPlace

variable [∀ v : Place K (RatFunc K), v.DCoordGenerates] [Nontrivial Ω[(RatFunc K)⁄K]]
variable {w : HeightOneSpectrum K[X]}

local notation "v" => Place.ofHeightOneSpectrum (K := K) (F := RatFunc K) w

end PerPlace
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero Module FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Module IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing Module.IsLocalRing KaehlerDifferential FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.KaehlerDifferential Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

p2m_open_scoped "Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial"

p2m_open "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section FinitePlaces

variable {K : Type*} [Field K]
variable {w : HeightOneSpectrum K[X]}

local notation "v" => Place.ofHeightOneSpectrum (K := K) (F := RatFunc K) w

end FinitePlaces
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section PlaceInftySide

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (ratFuncDifferentialCoeff)
theorem ord_placeInfty_ratFuncDifferentialCoeff_ge {g : RatFunc K} (hg : g ≠ 0)
    (hW : g.num.derivative * g.denom - g.num * g.denom.derivative ≠ 0) :
    (RationalFunctionField.placeInfty K).ord g + 1 ≤ (RationalFunctionField.placeInfty K).ord (ratFuncDifferentialCoeff K g) :=
  _root_.FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.ord_placeInfty_ratFuncDifferentialCoeff_ge hg hW

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (dX)
theorem exists_dXCoeff_ord_ge_two_of_ord_placeInfty_eq_zero {g : RatFunc K}
    (hg : g ≠ 0) (hord : (RationalFunctionField.placeInfty K).ord g = 0) :
    ∃ e : RatFunc K, (e = 0 ∨ 2 ≤ (RationalFunctionField.placeInfty K).ord e) ∧
      KaehlerDifferential.D K (RatFunc K) g = e • dX K :=
  _root_.FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.exists_dXCoeff_ord_ge_two_of_ord_placeInfty_eq_zero hg hord

theorem exists_unit_dXCoeff_of_ord_placeInfty_eq_neg_one {h : RatFunc K}
    (hh : h ≠ 0) (hord : (RationalFunctionField.placeInfty K).ord h = -1) :
    ∃ b : RatFunc K, b ≠ 0 ∧ (RationalFunctionField.placeInfty K).ord b = 0 ∧
      KaehlerDifferential.D K (RatFunc K) h = b • dX K :=
  _root_.FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.exists_unit_dXCoeff_of_ord_placeInfty_eq_neg_one hh hord

theorem exists_dXCoeff_ord_two_of_ord_placeInfty_eq_one {f : RatFunc K}
    (hf : f ≠ 0) (hord : (RationalFunctionField.placeInfty K).ord f = 1) :
    ∃ e : RatFunc K, e ≠ 0 ∧ (RationalFunctionField.placeInfty K).ord e = 2 ∧
      KaehlerDifferential.D K (RatFunc K) f = e • dX K :=
  _root_.FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.exists_dXCoeff_ord_two_of_ord_placeInfty_eq_one hf hord

end PlaceInftySide
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

set_option linter.unusedSectionVars false

set_option synthInstance.maxHeartbeats 3200000
set_option maxHeartbeats 6400000

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero Module FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Module IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing Module.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section CompletedLocalResidue

variable (K F : Type*) [Field K] [Field F] [Algebra K F]
variable (E : Type*) [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]

variable {K F E}

variable (K F E)
variable [HasCanonicalLocalResidueKStar K E] [HasCanonicalLocalResidueKStar K F]
variable [Algebra.IsIntegral E F]

def FiberKaehlerCotraceResidueIdentity : Prop :=
  ∀ [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]
    {ωE : Ω[E⁄K]} (_ : ωE ≠ 0) (_ : kaehlerPullback K F E ωE ≠ 0)
    (v : Place K E) (f : F),
    ∑ w ∈ v.fiber F, kaehlerResidueTerm (kaehlerPullback K F E ωE) (diagonalHom K F f) w
      = kaehlerResidueTerm ωE (diagonalHom K E (Algebra.trace E F f)) v

end CompletedLocalResidue
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

namespace ModularCurve
p2m_open "ModularCurve"

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial IntermediateField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IntermediateField"

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end ModularCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero Module FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Module IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing Module.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

section KaehlerCotrace

variable (K E F : Type*) [Field K] [Field E] [Field F]
  [Algebra K E] [Algebra K F] [Algebra E F] [IsScalarTower K E F]

variable {K E F}

theorem kaehlerCotrace_D (e : E) :
    kaehlerCotrace K E F (KaehlerDifferential.D K E e)
      = KaehlerDifferential.D K F (algebraMap E F e) :=
  KaehlerDifferential.map_D K K E F e

theorem kaehlerCotrace_smul_algebraMap (e : E) (ωE : Ω[E⁄K]) :
    kaehlerCotrace K E F (e • ωE) = (algebraMap E F e) • kaehlerCotrace K E F ωE := by
  rw [LinearMap.map_smul, algebra_compatible_smul F e]

end KaehlerCotrace
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

set_option linter.unusedSectionVars false

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero Module FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Module IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing Module.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

section SeparatingWitness

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [HasCanonicalLocalResidueKStar K F]
variable {E : Type*} [Field E] [Algebra K E] [HasCanonicalLocalResidueKStar K E] [Algebra E F] [IsScalarTower K E F]

theorem kaehlerCotrace_dCoord_ne_zero_of_exists
    (v : Place K E) [v.DCoordGenerates]
    {ωE₀ : Ω[E⁄K]} (h : kaehlerCotrace K E F ωE₀ ≠ 0) :
    kaehlerCotrace K E F v.dCoord ≠ 0 := by
  intro hdc
  apply h
  rw [← v.differentialCoeff_smul_dCoord ωE₀, kaehlerCotrace_smul_algebraMap, hdc, smul_zero]

theorem exists_kaehlerCotrace_ne_zero_of_D_algebraMap_ne_zero
    {e : E} (he : KaehlerDifferential.D K F (algebraMap E F e) ≠ 0) :
    ∃ ωE : Ω[E⁄K], kaehlerCotrace K E F ωE ≠ 0 :=
  ⟨KaehlerDifferential.D K E e, by rw [kaehlerCotrace_D]; exact he⟩

end SeparatingWitness
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

set_option linter.unusedSectionVars false

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero Module FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Module IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing Module.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

section CotraceInjective

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]

theorem kaehlerCotrace_injective_iff_dCoord_ne_zero
    (v : Place K E) [v.DCoordGenerates] [Nontrivial Ω[E⁄K]] :
    Function.Injective (kaehlerCotrace K E F) ↔ kaehlerCotrace K E F v.dCoord ≠ 0 := by
  constructor
  · intro hinj h0
    exact v.dCoord_ne_zero (hinj (h0.trans (_root_.map_zero _).symm))
  · intro hne ωE ωE' heq
    obtain ⟨e, rfl⟩ := v.exists_eq_smul_dCoord ωE
    obtain ⟨e', rfl⟩ := v.exists_eq_smul_dCoord ωE'
    rw [kaehlerCotrace_smul_algebraMap, kaehlerCotrace_smul_algebraMap] at heq
    have hee' : algebraMap E F e = algebraMap E F e' :=
      smul_left_injective F hne heq
    rw [(algebraMap E F).injective hee']

variable [HasCanonicalLocalResidueKStar K F] [HasCanonicalLocalResidueKStar K E]

theorem kaehlerCotrace_injective_of_exists_ne_zero
    (v : Place K E) [v.DCoordGenerates] [Nontrivial Ω[E⁄K]]
    {ωE₀ : Ω[E⁄K]} (h : kaehlerCotrace K E F ωE₀ ≠ 0) :
    Function.Injective (kaehlerCotrace K E F) :=
  (kaehlerCotrace_injective_iff_dCoord_ne_zero v).mpr
    (kaehlerCotrace_dCoord_ne_zero_of_exists v h)

theorem kaehlerCotrace_injective_of_D_algebraMap_ne_zero
    (v : Place K E) [v.DCoordGenerates] [Nontrivial Ω[E⁄K]]
    {e : E} (he : KaehlerDifferential.D K F (algebraMap E F e) ≠ 0) :
    Function.Injective (kaehlerCotrace K E F) :=
  let ⟨_, hωE⟩ := exists_kaehlerCotrace_ne_zero_of_D_algebraMap_ne_zero he
  kaehlerCotrace_injective_of_exists_ne_zero v hωE

end CotraceInjective
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

set_option linter.unusedSectionVars false

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero Module FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Module IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing Module.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

p2m_open_scoped "Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial"
p2m_open "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField"

section CotraceDifferential

variable (K : Type*) [Field K]
variable (F : Type*) [Field F] [Algebra K F] [HasCanonicalLocalResidueKStar K F]
variable [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (dX)
theorem kaehlerCotrace_dX_eq :
    kaehlerCotrace K (RatFunc K) F (dX K)
      = KaehlerDifferential.D K F (algebraMap (RatFunc K) F RatFunc.X) :=
  kaehlerCotrace_D RatFunc.X

end CotraceDifferential
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section SeparatingCarrier

variable (K : Type*) [Field K]
variable (F : Type*) [Field F] [Algebra K F] [HasCanonicalLocalResidueKStar K F] [Algebra (RatFunc K) F]

def IsSeparatingTranscendental : Prop :=
  KaehlerDifferential.D K F (algebraMap (RatFunc K) F RatFunc.X) ≠ 0

end SeparatingCarrier
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section SeparatingElement

variable (K : Type*) [Field K]
variable (F : Type*) [Field F] [Algebra K F] [HasCanonicalLocalResidueKStar K F]
variable [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (dX)
theorem kaehlerCotrace_dX_ne_zero_of_isSeparatingTranscendental
    (hsep : IsSeparatingTranscendental K F) :
    kaehlerCotrace K (RatFunc K) F (dX K) ≠ 0 := by
  rw [kaehlerCotrace_dX_eq]; exact hsep

theorem isSeparatingTranscendental_iff_kaehlerCotrace_dX_ne_zero :
    IsSeparatingTranscendental K F ↔ kaehlerCotrace K (RatFunc K) F (dX K) ≠ 0 := by
  rw [IsSeparatingTranscendental, kaehlerCotrace_dX_eq]

end SeparatingElement
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

set_option linter.unusedSectionVars false

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero Module FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Module IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing Module.IsLocalRing TensorProduct FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.TensorProduct"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

p2m_open_scoped "Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial"
p2m_open "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField"

section SepIffInjective

variable (K : Type*) [Field K]
variable (F : Type*) [Field F] [Algebra K F] [HasCanonicalLocalResidueKStar K F]
variable [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (dX_ne_zero)
theorem isSeparatingTranscendental_iff_kaehlerCotrace_injective
    [HasCanonicalLocalResidueKStar K (RatFunc K)]
    (v : Place K (RatFunc K)) [v.DCoordGenerates] [Nontrivial Ω[(RatFunc K)⁄K]] :
    IsSeparatingTranscendental K F ↔ Function.Injective (kaehlerCotrace K (RatFunc K) F) := by
  constructor
  · exact fun hsep => kaehlerCotrace_injective_of_D_algebraMap_ne_zero v hsep
  · intro hinj
    rw [isSeparatingTranscendental_iff_kaehlerCotrace_dX_ne_zero]
    exact fun h0 => dX_ne_zero K (hinj (h0.trans (_root_.map_zero _).symm))

end SepIffInjective
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section MapBaseChangeSurj

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [HasCanonicalLocalResidueKStar K F]
variable {E : Type*} [Field E] [Algebra K E] [HasCanonicalLocalResidueKStar K E] [Algebra E F] [IsScalarTower K E F]

theorem surjective_mapBaseChange_of_formallyUnramified [Algebra.FormallyUnramified E F] :
    Function.Surjective (KaehlerDifferential.mapBaseChange K E F) := by
  rw [← LinearMap.range_eq_top, KaehlerDifferential.range_mapBaseChange]
  exact LinearMap.ker_eq_top.mpr (Subsingleton.elim _ _)

end MapBaseChangeSurj
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section CotraceNeZero

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [HasCanonicalLocalResidueKStar K F]
variable {E : Type*} [Field E] [Algebra K E] [HasCanonicalLocalResidueKStar K E] [Algebra E F] [IsScalarTower K E F]

theorem exists_kaehlerCotrace_ne_zero_of_formallyUnramified
    [Algebra.FormallyUnramified E F] [Nontrivial Ω[F⁄K]] :
    ∃ ωE : Ω[E⁄K], kaehlerCotrace K E F ωE ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h

  have hmap0 : ∀ t, KaehlerDifferential.mapBaseChange K E F t = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact _root_.map_zero _
    | tmul f ωE =>
        rw [KaehlerDifferential.mapBaseChange_tmul]
        show f • kaehlerCotrace K E F ωE = 0
        rw [h ωE, smul_zero]
    | add a b ha hb => rw [map_add, ha, hb, add_zero]

  obtain ⟨ωF, hωF⟩ := exists_ne (0 : Ω[F⁄K])
  obtain ⟨t, ht⟩ := surjective_mapBaseChange_of_formallyUnramified (K := K) (E := E) (F := F) ωF
  exact hωF (ht ▸ hmap0 t)

end CotraceNeZero
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section CotraceInjective

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [HasCanonicalLocalResidueKStar K F]
variable {E : Type*} [Field E] [Algebra K E] [HasCanonicalLocalResidueKStar K E] [Algebra E F] [IsScalarTower K E F]

theorem kaehlerCotrace_injective_of_formallyUnramified
    (v : Place K E) [v.DCoordGenerates] [Nontrivial Ω[E⁄K]]
    [Algebra.FormallyUnramified E F] [Nontrivial Ω[F⁄K]] :
    Function.Injective (kaehlerCotrace K E F) := by
  obtain ⟨ωE₀, hωE₀⟩ :=
    exists_kaehlerCotrace_ne_zero_of_formallyUnramified (K := K) (E := E) (F := F)
  exact kaehlerCotrace_injective_of_exists_ne_zero v hωE₀

end CotraceInjective
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section SepDischarge

variable (K : Type*) [Field K]
variable (F : Type*) [Field F] [Algebra K F] [HasCanonicalLocalResidueKStar K F]
variable [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]

theorem isSeparatingTranscendental_of_formallyUnramified
    [HasCanonicalLocalResidueKStar K (RatFunc K)]
    (v : Place K (RatFunc K)) [v.DCoordGenerates] [Nontrivial Ω[(RatFunc K)⁄K]]
    [Algebra.FormallyUnramified (RatFunc K) F] [Nontrivial Ω[F⁄K]] :
    IsSeparatingTranscendental K F :=
  (isSeparatingTranscendental_iff_kaehlerCotrace_injective K F v).mpr
    (kaehlerCotrace_injective_of_formallyUnramified v)

theorem isSeparatingTranscendental_of_isSeparable
    [HasCanonicalLocalResidueKStar K (RatFunc K)]
    (v : Place K (RatFunc K)) [v.DCoordGenerates] [Nontrivial Ω[(RatFunc K)⁄K]]
    [Algebra.IsSeparable (RatFunc K) F] [Nontrivial Ω[F⁄K]] :
    IsSeparatingTranscendental K F :=
  haveI := Algebra.FormallyUnramified.of_isSeparable (RatFunc K) F
  isSeparatingTranscendental_of_formallyUnramified K F v

end SepDischarge
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

set_option linter.unusedSectionVars false

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero Module FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Module IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing Module.IsLocalRing TensorProduct FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.TensorProduct"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

p2m_open_scoped "Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial"
p2m_open "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField"

section CotraceDifferentialSeparable

variable (K : Type*) [Field K]
variable (F : Type*) [Field F] [Algebra K F] [HasCanonicalLocalResidueKStar K F]
variable [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (dX)
theorem kaehlerCotrace_dX_ne_zero_of_isSeparable
    [HasCanonicalLocalResidueKStar K (RatFunc K)]
    (v : Place K (RatFunc K)) [v.DCoordGenerates] [Nontrivial Ω[(RatFunc K)⁄K]]
    [Algebra.IsSeparable (RatFunc K) F] [Nontrivial Ω[F⁄K]] :
    kaehlerCotrace K (RatFunc K) F (dX K) ≠ 0 :=
  kaehlerCotrace_dX_ne_zero_of_isSeparatingTranscendental K F
    (isSeparatingTranscendental_of_isSeparable K F v)

end CotraceDifferentialSeparable
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

set_option linter.unusedSectionVars false

set_option synthInstance.maxHeartbeats 3200000
set_option maxHeartbeats 6400000

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero Module FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Module IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing Module.IsLocalRing"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

section ResidueFormComparison

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [HasCanonicalLocalResidueKStar K F]
variable {E : Type*} [Field E] [Algebra K E] [HasCanonicalLocalResidueKStar K E] [Algebra E F] [IsScalarTower K E F]

theorem kaehlerPullback_eq_kaehlerCotrace (ωE : Ω[E⁄K]) :
    kaehlerPullback K F E ωE = kaehlerCotrace K E F ωE := rfl

end ResidueFormComparison
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section ResidueHypotheses

variable (K F : Type*) [Field K] [Field F] [Algebra K F] [HasCanonicalLocalResidueKStar K F]
variable (E : Type*) [Field E] [Algebra K E] [HasCanonicalLocalResidueKStar K E] [Algebra E F] [IsScalarTower K E F]
variable [HasLocalResidue K E] [HasLocalResidue K F]
variable [Algebra.IsIntegral E F]

def CotraceResidueIdentityOnFiberLocalized : Prop :=
  ∀ [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]
    {ωE : Ω[E⁄K]} (_ : ωE ≠ 0) (_ : kaehlerPullback K F E ωE ≠ 0)
    (v : Place K E) (p : F),
    (∀ w₁ ∈ v.fiber F, ∀ w₂ ∈ v.fiber F,
      p ∉ w₁.regularSubmodule (kaehlerPullback K F E ωE) →
      p ∉ w₂.regularSubmodule (kaehlerPullback K F E ωE) → w₁ = w₂) →
    ∑ w ∈ v.fiber F, kaehlerResidueTerm (kaehlerPullback K F E ωE) (diagonalHom K F p) w
      = kaehlerResidueTerm ωE (diagonalHom K E (Algebra.trace E F p)) v

def CotraceFiberLocalizedPolarApprox : Prop :=
  ∀ [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]
    {ωE : Ω[E⁄K]} (_ : ωE ≠ 0) (_ : kaehlerPullback K F E ωE ≠ 0)
    (v : Place K E) (w : Place K F) (_ : w ∈ v.fiber F) (n : ℕ) (f : F)
    (_ : f ∈ w.regularPoleSubmodule (kaehlerPullback K F E ωE) (n + 1)),
    ∃ p : F,
      f - p ∈ w.regularPoleSubmodule (kaehlerPullback K F E ωE) n ∧
      ∀ w' ∈ v.fiber F, w' ≠ w → p ∈ w'.regularSubmodule (kaehlerPullback K F E ωE)

end ResidueHypotheses
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

namespace ModularCurve
p2m_open "ModularCurve"

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial"

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end ModularCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

noncomputable section

p2m_open "KaehlerDifferential FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.KaehlerDifferential"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

p2m_open "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

namespace ModularCurve
p2m_open "ModularCurve"

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve IntermediateField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IntermediateField"

end ModularCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero Module FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Module IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing Module.IsLocalRing KaehlerDifferential FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.KaehlerDifferential Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

p2m_open_scoped "Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial"

p2m_open "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

noncomputable section

p2m_open "KaehlerDifferential FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.KaehlerDifferential"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

p2m_open_scoped "Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial"
p2m_open "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField"

section PerfectDCoord

variable (K : Type*) [Field K] [PerfectField K]

namespace RationalFunctionField

attribute [local instance] FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.RationalFunctionField.instDCoordGeneratesPerfectField

end RationalFunctionField
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end PerfectDCoord
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section Profile

variable (K : Type*) [Field K]

section PerfectProfileValues

variable [PerfectField K] [DecidableEq (RatFunc K)]

attribute [local instance] FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.RationalFunctionField.instDCoordGeneratesPerfectField
open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (dX_ne_zero)
theorem p1DifferentialCoeffUnitFinite_dX_of_perfectField :
    P1DifferentialCoeffUnitFinite K (dX_ne_zero K) :=
  _root_.FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.p1DifferentialCoeffUnitFinite_dX_of_perfectField K

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (dX)
theorem ordDifferential_dX_of_ne_placeInfty_of_perfectField {v : Place K (RatFunc K)}
    (hv : v ≠ RationalFunctionField.placeInfty K) : v.ordDifferential (dX K) = 0 := by
  rw [Place.ordDifferential]
  exact p1DifferentialCoeffUnitFinite_dX_of_perfectField K v hv

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (ordDifferentialWellDefined_ratFunc_of_perfectField)
theorem ordDifferential_dX_placeInfty_of_perfectField :
    (RationalFunctionField.placeInfty K).ordDifferential (dX K) = -2 :=
  ordDifferential_placeInfty_D_ratFuncX K
    (ordDifferentialWellDefined_ratFunc_of_perfectField K)

end PerfectProfileValues
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end Profile
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

set_option linter.unusedSectionVars false

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero Module FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Module IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing Module.IsLocalRing KaehlerDifferential FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.KaehlerDifferential Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

p2m_open_scoped "Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial"

p2m_open "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section S18AliasT2
namespace AlgebraicCurve p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod" end AlgebraicCurve
end S18AliasT2
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

set_option maxHeartbeats 6400000
set_option linter.unusedSectionVars false

noncomputable section

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

p2m_open_scoped "Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial"
p2m_open "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section Engine

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [HasCanonicalLocalResidueKStar K F] [HasCanonicalDivisor (K := K) (F := F)]
variable [∀ w : Place K F, w.DCoordGenerates]
variable {E : Type*} [Field E] [Algebra K E]
variable [HasCanonicalLocalResidueKStar K E] [HasCanonicalDivisor (K := K) (F := E)]
variable [∀ v : Place K E, v.DCoordGenerates]
variable [Algebra E F] [IsScalarTower K E F] [Algebra.IsIntegral E F]

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (kaehlerResidueTermKFam_smul_diagonal)
theorem residueTheoremK_of_cotraceResidueIdentityK
    [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]
    (hE : ResidueTheoremK K E)
    {ωE₀ : Ω[E⁄K]} (hωE₀ : ωE₀ ≠ 0) (hgen : kaehlerPullback K F E ωE₀ ≠ 0)
    (hIdentK : FiberKaehlerCotraceResidueIdentityK K F E) :
    ResidueTheoremK K F := by
  intro RfamF _ ωF hωF f
  have : Nontrivial Ω[F⁄K] := ⟨ωF, 0, hωF⟩
  rcases isEmpty_or_nonempty (Place K F) with hempty | hne
  ·
    rw [weilOfKaehlerK_apply]
    exact finsum_eq_zero_of_forall_eq_zero fun w => (hempty.false w).elim
  obtain ⟨w₀⟩ := hne

  obtain ⟨RfamE, hident⟩ := hIdentK RfamF hωE₀ hgen

  have hcoeff : w₀.differentialCoeff (kaehlerPullback K F E ωE₀) ≠ 0 :=
    w₀.differentialCoeff_ne_zero hgen
  have hωF_eq : ωF = (w₀.differentialCoeff ωF
      * (w₀.differentialCoeff (kaehlerPullback K F E ωE₀))⁻¹)
        • kaehlerPullback K F E ωE₀ := by
    have key : (w₀.differentialCoeff ωF
        * (w₀.differentialCoeff (kaehlerPullback K F E ωE₀))⁻¹)
          • kaehlerPullback K F E ωE₀ = ωF := by
      calc (w₀.differentialCoeff ωF
            * (w₀.differentialCoeff (kaehlerPullback K F E ωE₀))⁻¹)
              • kaehlerPullback K F E ωE₀
          = (w₀.differentialCoeff ωF
              * (w₀.differentialCoeff (kaehlerPullback K F E ωE₀))⁻¹)
                • (w₀.differentialCoeff (kaehlerPullback K F E ωE₀) • w₀.dCoord) := by
            rw [w₀.differentialCoeff_smul_dCoord]
        _ = ((w₀.differentialCoeff ωF
              * (w₀.differentialCoeff (kaehlerPullback K F E ωE₀))⁻¹)
                * w₀.differentialCoeff (kaehlerPullback K F E ωE₀)) • w₀.dCoord := by
            rw [smul_smul]
        _ = w₀.differentialCoeff ωF • w₀.dCoord := by
            rw [mul_assoc, inv_mul_cancel₀ hcoeff, mul_one]
        _ = ωF := w₀.differentialCoeff_smul_dCoord ωF
    exact key.symm

  have hterm : ∀ w : Place K F,
      kaehlerResidueTermKFam RfamF ωF (diagonalHom K F f) w
        = kaehlerResidueTermKFam RfamF (kaehlerPullback K F E ωE₀)
            (diagonalHom K F ((w₀.differentialCoeff ωF
              * (w₀.differentialCoeff (kaehlerPullback K F E ωE₀))⁻¹) * f)) w := by
    intro w
    conv_lhs => rw [hωF_eq]
    exact kaehlerResidueTermKFam_smul_diagonal RfamF _ (kaehlerPullback K F E ωE₀) f w

  have hsup : (Function.support (kaehlerResidueTermKFam RfamF (kaehlerPullback K F E ωE₀)
      (diagonalHom K F ((w₀.differentialCoeff ωF
        * (w₀.differentialCoeff (kaehlerPullback K F E ωE₀))⁻¹) * f)))).Finite :=
    kaehlerResidueTermKFam_support_finite_of_adeleSpace RfamF hgen
      (diagonal_mem_adeleSpace _)

  calc weilOfKaehlerK RfamF hωF ⟨diagonalHom K F f, diagonal_mem_adeleSpace f⟩
      = ∑ᶠ w : Place K F, kaehlerResidueTermKFam RfamF ωF (diagonalHom K F f) w :=
        weilOfKaehlerK_apply RfamF hωF _
    _ = ∑ᶠ w : Place K F, kaehlerResidueTermKFam RfamF (kaehlerPullback K F E ωE₀)
          (diagonalHom K F ((w₀.differentialCoeff ωF
            * (w₀.differentialCoeff (kaehlerPullback K F E ωE₀))⁻¹) * f)) w :=
        finsum_congr hterm
    _ = ∑ᶠ v : Place K E, ∑ w ∈ v.fiber F,
          kaehlerResidueTermKFam RfamF (kaehlerPullback K F E ωE₀)
            (diagonalHom K F ((w₀.differentialCoeff ωF
              * (w₀.differentialCoeff (kaehlerPullback K F E ωE₀))⁻¹) * f)) w :=
        finsum_place_eq_finsum_fiber_sum (E := E) _ hsup
    _ = ∑ᶠ v : Place K E, kaehlerResidueTermKFam RfamE ωE₀
          (diagonalHom K E (Algebra.trace E F ((w₀.differentialCoeff ωF
            * (w₀.differentialCoeff (kaehlerPullback K F E ωE₀))⁻¹) * f))) v :=
        finsum_congr fun v => hident v _
    _ = 0 := by
        have h0 := hE RfamE hωE₀ (Algebra.trace E F ((w₀.differentialCoeff ωF
          * (w₀.differentialCoeff (kaehlerPullback K F E ωE₀))⁻¹) * f))
        rw [weilOfKaehlerK_apply] at h0
        exact h0

end Engine
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section RatFuncBaseCase

variable {K F : Type*} [Field K] [IsAlgClosed K] [DecidableEq (RatFunc K)]
variable [Field F] [Algebra K F] [HasCanonicalLocalResidueKStar K F]
variable [HasCanonicalDivisor (K := K) (F := F)] [∀ w : Place K F, w.DCoordGenerates]
variable [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
variable [Algebra.IsIntegral (RatFunc K) F]

attribute [local instance] FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.RationalFunctionField.instDCoordGeneratesPerfectField
attribute [local instance] FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.instHasCanonicalDivisorRatFuncPerfectField
open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (dX dX_ne_zero)
theorem residueTheoremK_of_cotraceResidueIdentityK_ratFunc_isAlgClosed
    [HasPrincipalDivisors K F]
    (hgen : kaehlerPullback K F (RatFunc K) (dX K) ≠ 0)
    (hIdentK : FiberKaehlerCotraceResidueIdentityK K F (RatFunc K)) :
    ResidueTheoremK K F :=
  residueTheoremK_of_cotraceResidueIdentityK
    (FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.solution K)
    (dX_ne_zero K) hgen hIdentK

end RatFuncBaseCase
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

noncomputable section

p2m_open "Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve WeierstrassCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WeierstrassCurve ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing"

p2m_open_scoped "WeierstrassCurve.Affine FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WeierstrassCurve.Affine"

namespace PlaceEqOfDedekindLe

open ModularCurve.ElevenA1

local notation "Qbar" => AlgebraicClosure ℚ

set_option linter.unusedSectionVars false

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

section DVRSandwich

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

theorem t3_toValuationSubring_eq_of_dedekind_le
    (O : ValuationSubring F) (hO : IsDedekindDomain O)
    (v : Place k F) (hle : O ≤ v.toValuationSubring) :
    v.toValuationSubring = O := by
  have := hO
  have hSP : O.ofPrime (O.idealOfLE v.toValuationSubring hle) = v.toValuationSubring :=
    ValuationSubring.ofPrime_idealOfLE O v.toValuationSubring hle
  rcases eq_or_ne (O.idealOfLE v.toValuationSubring hle) ⊥ with hP | hP
  ·
    exfalso
    apply v.ne_top'
    have h2 : O.ofPrime ⊥ ≤ O.ofPrime (O.idealOfLE v.toValuationSubring hle) :=
      ValuationSubring.ofPrime_le_of_le (h := hP.le)
    rw [ValuationSubring.ofPrime_bot] at h2
    exact top_le_iff.mp (le_trans h2 hSP.le)
  ·
    have hPmax : (O.idealOfLE v.toValuationSubring hle).IsMaximal :=
      Ideal.IsPrime.isMaximal inferInstance hP
    have hPeq : O.idealOfLE v.toValuationSubring hle = IsLocalRing.maximalIdeal O :=
      IsLocalRing.eq_maximalIdeal hPmax
    have h3 : O.ofPrime (O.idealOfLE v.toValuationSubring hle)
        = O.ofPrime (IsLocalRing.maximalIdeal O) :=
      le_antisymm (ValuationSubring.ofPrime_le_of_le (h := hPeq.ge))
        (ValuationSubring.ofPrime_le_of_le (h := hPeq.le))
    rw [ValuationSubring.ofPrime_top] at h3
    rw [hSP] at h3
    exact h3

theorem t3_place_eq_of_dedekind_le
    (O : ValuationSubring F) (hO : IsDedekindDomain O)
    (v w : Place k F) (hv : O ≤ v.toValuationSubring) (hw : O ≤ w.toValuationSubring) :
    v = w :=
  Place.ext ((t3_toValuationSubring_eq_of_dedekind_le O hO v hv).trans
    (t3_toValuationSubring_eq_of_dedekind_le O hO w hw).symm)

theorem t3_place_eq_of_toValuationSubring_le
    (v w : Place k F) (h : v.toValuationSubring ≤ w.toValuationSubring) : v = w :=
  t3_place_eq_of_dedekind_le v.toValuationSubring inferInstance v w le_rfl h

end DVRSandwich
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end PlaceEqOfDedekindLe
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

set_option linter.unusedSectionVars false

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

noncomputable section

p2m_open "IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero"

namespace ModularCurve
namespace FiberLocalizedPolarApprox
p2m_open "ModularCurve"

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve KaehlerDifferential FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.KaehlerDifferential IntermediateField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IntermediateField CongruenceSubgroup"

section AuxiliaryLemmas₂

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem one_add_ne_zero_of_ord_pos (v : Place K F) {g : F}
    (h : 0 < v.ord g) : (1 : F) + g ≠ 0 := by
  intro hcon
  have hg1 : g = -(1 : F) := by
    rw [add_comm] at hcon
    exact eq_neg_of_add_eq_zero_left hcon
  have h0 : v.ord g = 0 := by rw [hg1, AlgebraicCurve.Place.ord_neg, v.ord_one]
  omega

theorem ord_one_add_of_ord_pos₂ (v : Place K F) {g : F} (hg : g ≠ 0)
    (h : 0 < v.ord g) : v.ord (1 + g) = 0 := by
  have hmin := v.ord_add_eq_min (f := (1 : F)) one_ne_zero hg
    (by rw [v.ord_one]; omega)
  rw [v.ord_one] at hmin
  rw [hmin, min_eq_left h.le]

theorem ord_one_add_of_ord_neg (v : Place K F) {g : F} (hg : g ≠ 0)
    (h : v.ord g < 0) : v.ord (1 + g) = v.ord g := by
  have hmin := v.ord_add_eq_min (f := (1 : F)) one_ne_zero hg
    (by rw [v.ord_one]; omega)
  rw [v.ord_one] at hmin
  rw [hmin, min_eq_right h.le]

theorem exists_ord_pos_ord_neg {w₁ w₂ : Place K F} (h : w₁ ≠ w₂) :
    ∃ u : F, u ≠ 0 ∧ 0 < w₁.ord u ∧ w₂.ord u < 0 := by
  have h12 : ¬(w₁.toValuationSubring ≤ w₂.toValuationSubring) := fun hle =>
    h (PlaceEqOfDedekindLe.t3_place_eq_of_toValuationSubring_le w₁ w₂ hle)
  have h21 : ¬(w₂.toValuationSubring ≤ w₁.toValuationSubring) := fun hle =>
    h.symm (PlaceEqOfDedekindLe.t3_place_eq_of_toValuationSubring_le w₂ w₁ hle)
  obtain ⟨x, hx1, hx2⟩ := SetLike.not_le_iff_exists.mp h12
  obtain ⟨y, hy2, hy1⟩ := SetLike.not_le_iff_exists.mp h21
  have hx0 : x ≠ 0 := by rintro rfl; exact hx2 (zero_mem _)
  have hy0 : y ≠ 0 := by rintro rfl; exact hy1 (zero_mem _)
  have hx1o : 0 ≤ w₁.ord x := w₁.ord_nonneg_of_mem hx1
  have hy2o : 0 ≤ w₂.ord y := w₂.ord_nonneg_of_mem hy2
  have hx2o : w₂.ord x < 0 := by
    by_contra hcon
    rw [not_lt] at hcon
    exact hx2 (w₂.mem_of_ord_nonneg hx0 hcon)
  have hy1o : w₁.ord y < 0 := by
    by_contra hcon
    rw [not_lt] at hcon
    exact hy1 (w₁.mem_of_ord_nonneg hy0 hcon)
  refine ⟨x * y⁻¹, mul_ne_zero hx0 (inv_ne_zero hy0), ?_, ?_⟩
  · rw [w₁.ord_mul hx0 (inv_ne_zero hy0), w₁.ord_inv]
    omega
  · rw [w₂.ord_mul hx0 (inv_ne_zero hy0), w₂.ord_inv]
    omega

theorem exists_ord_pos_and_forall_ord_neg (w : Place K F) (S : Finset (Place K F)) (hw : w ∉ S) :
    ∃ u : F, u ≠ 0 ∧ 0 < w.ord u ∧ ∀ w' ∈ S, w'.ord u < 0 := by
  classical
  revert hw
  induction S using Finset.induction_on with
  | empty =>
    intro _
    obtain ⟨g, hg0, hgord⟩ := w.exists_ord_pos
    exact ⟨g, hg0, hgord, fun w' hw' => absurd hw' (Finset.notMem_empty w')⟩
  | @insert a S' ha ih =>
    intro hw
    have hwa : w ≠ a := fun hcon => hw (hcon ▸ Finset.mem_insert_self a S')
    have hwS' : w ∉ S' := fun hcon => hw (Finset.mem_insert_of_mem hcon)
    obtain ⟨y, hy0, hyw, hyS'⟩ := ih hwS'
    obtain ⟨z, hz0, hzw, hza⟩ := exists_ord_pos_ord_neg hwa
    rcases lt_trichotomy (a.ord y) 0 with hneg | hzero | hpos
    ·
      refine ⟨y, hy0, hyw, fun w' hw' => ?_⟩
      rcases Finset.mem_insert.mp hw' with rfl | hw'S'
      · exact hneg
      · exact hyS' w' hw'S'
    ·
      obtain ⟨r, hr1, hrB⟩ : ∃ r : ℕ, 1 ≤ r ∧ ∀ w' ∈ S', w'.ord z < (r : ℤ) := by
        refine ⟨S'.sup (fun w' => (w'.ord z).toNat) + 1, Nat.le_add_left 1 _,
          fun w' hw' => ?_⟩
        have hle : (w'.ord z).toNat ≤ S'.sup (fun p => (p.ord z).toNat) :=
          Finset.le_sup (f := fun p => (p.ord z).toNat) hw'
        have h1 : w'.ord z ≤ ((w'.ord z).toNat : ℤ) := Int.self_le_toNat _
        have h2 : ((w'.ord z).toNat : ℤ)
            ≤ ((S'.sup (fun p => (p.ord z).toNat) : ℕ) : ℤ) := by exact_mod_cast hle
        omega
      have hyr0 : y ^ r ≠ 0 := pow_ne_zero r hy0
      have hordeq : ∀ p : Place K F, p.ord (y ^ r * z) = (r : ℤ) * p.ord y + p.ord z :=
        fun p => by rw [p.ord_mul hyr0 hz0, AlgebraicCurve.Place.ord_pow]
      refine ⟨y ^ r * z, mul_ne_zero hyr0 hz0, ?_, fun w' hw' => ?_⟩
      · rw [hordeq w]
        have hnn : 0 ≤ (r : ℤ) * w.ord y := mul_nonneg (by omega) hyw.le
        linarith
      · rcases Finset.mem_insert.mp hw' with rfl | hw'S'
        · rw [hordeq w', hzero, mul_zero, zero_add]
          exact hza
        · rw [hordeq w']
          have h1 : w'.ord y ≤ -1 := by have := hyS' w' hw'S'; omega
          have h2 : (r : ℤ) * w'.ord y ≤ (r : ℤ) * (-1) :=
            mul_le_mul_of_nonneg_left h1 (by omega)
          have h3 := hrB w' hw'S'
          linarith
    ·
      obtain ⟨r, hr1, hrB⟩ : ∃ r : ℕ, 1 ≤ r ∧ ∀ w' ∈ S', w'.ord z < (r : ℤ) := by
        refine ⟨S'.sup (fun w' => (w'.ord z).toNat) + 1, Nat.le_add_left 1 _,
          fun w' hw' => ?_⟩
        have hle : (w'.ord z).toNat ≤ S'.sup (fun p => (p.ord z).toNat) :=
          Finset.le_sup (f := fun p => (p.ord z).toNat) hw'
        have h1 : w'.ord z ≤ ((w'.ord z).toNat : ℤ) := Int.self_le_toNat _
        have h2 : ((w'.ord z).toNat : ℤ)
            ≤ ((S'.sup (fun p => (p.ord z).toNat) : ℕ) : ℤ) := by exact_mod_cast hle
        omega
      have hyr0 : y ^ r ≠ 0 := pow_ne_zero r hy0
      have hone : (1 : F) + y ^ r ≠ 0 :=
        one_add_ne_zero_of_ord_pos a
          (by rw [AlgebraicCurve.Place.ord_pow]; exact mul_pos (by omega) hpos)
      have hordw : w.ord (1 + y ^ r) = 0 :=
        ord_one_add_of_ord_pos₂ w hyr0
          (by rw [AlgebraicCurve.Place.ord_pow]; exact mul_pos (by omega) hyw)
      have horda : a.ord (1 + y ^ r) = 0 :=
        ord_one_add_of_ord_pos₂ a hyr0
          (by rw [AlgebraicCurve.Place.ord_pow]; exact mul_pos (by omega) hpos)
      refine ⟨z * (1 + y ^ r), mul_ne_zero hz0 hone, ?_, fun w' hw' => ?_⟩
      · rw [w.ord_mul hz0 hone, hordw]
        omega
      · rcases Finset.mem_insert.mp hw' with rfl | hw'S'
        · rw [w'.ord_mul hz0 hone, horda]
          omega
        · have hyneg : w'.ord (y ^ r) < 0 := by
            rw [AlgebraicCurve.Place.ord_pow]
            exact mul_neg_of_pos_of_neg (by omega) (hyS' w' hw'S')
          have hordw' : w'.ord (1 + y ^ r) = (r : ℤ) * w'.ord y := by
            rw [ord_one_add_of_ord_neg w' hyr0 hyneg, AlgebraicCurve.Place.ord_pow]
          rw [w'.ord_mul hz0 hone, hordw']
          have h1 : w'.ord y ≤ -1 := by have := hyS' w' hw'S'; omega
          have h2 : (r : ℤ) * w'.ord y ≤ (r : ℤ) * (-1) :=
            mul_le_mul_of_nonneg_left h1 (by omega)
          have h3 := hrB w' hw'S'
          linarith

end AuxiliaryLemmas₂
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section RowB

theorem cotraceFiberLocalizedPolarApprox_holds
    (K F : Type*) [Field K] [Field F] [Algebra K F]
    (E : Type*) [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
    [HasLocalResidue K E] [HasCanonicalLocalResidueKStar K E] [HasLocalResidue K F] [HasCanonicalLocalResidueKStar K F]
    [Algebra.IsIntegral E F] :
    CotraceFiberLocalizedPolarApprox K F E := by
  intro _instE _existsInstanceOfLocalHypotheses ωE _hωE _hgen v w _hwfib n f hf
  classical
  set ωF := kaehlerPullback K F E ωE

  rcases eq_or_ne f 0 with rfl | hf0
  · refine ⟨0, ?_, fun w' _ _ => Submodule.zero_mem _⟩
    rw [sub_zero]
    exact Submodule.zero_mem _

  obtain ⟨u, hu0, huw, huS⟩ :=
    exists_ord_pos_and_forall_ord_neg w ((v.fiber F).erase w) (Finset.notMem_erase w _)

  obtain ⟨r, hr1, hrB⟩ : ∃ r : ℕ, 1 ≤ r ∧ ∀ w' ∈ (v.fiber F).erase w,
      -(w'.ord (f * w'.differentialCoeff ωF)) < (r : ℤ) := by
    refine ⟨((v.fiber F).erase w).sup
        (fun w' => (-(w'.ord (f * w'.differentialCoeff ωF))).toNat) + 1,
      Nat.le_add_left 1 _, fun w' hw' => ?_⟩
    have hle : (-(w'.ord (f * w'.differentialCoeff ωF))).toNat
        ≤ ((v.fiber F).erase w).sup
          (fun p => (-(p.ord (f * p.differentialCoeff ωF))).toNat) :=
      Finset.le_sup (f := fun p => (-(p.ord (f * p.differentialCoeff ωF))).toNat) hw'
    have h1 : -(w'.ord (f * w'.differentialCoeff ωF))
        ≤ ((-(w'.ord (f * w'.differentialCoeff ωF))).toNat : ℤ) := Int.self_le_toNat _
    have h2 : ((-(w'.ord (f * w'.differentialCoeff ωF))).toNat : ℤ)
        ≤ ((((v.fiber F).erase w).sup
          (fun p => (-(p.ord (f * p.differentialCoeff ωF))).toNat) : ℕ) : ℤ) := by
      exact_mod_cast hle
    omega
  have hr1' : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr1
  have hur0 : u ^ r ≠ 0 := pow_ne_zero r hu0
  have hone : (1 : F) + u ^ r ≠ 0 :=
    one_add_ne_zero_of_ord_pos w
      (by rw [AlgebraicCurve.Place.ord_pow]; exact mul_pos (by omega) huw)
  have hinv0 : ((1 : F) + u ^ r)⁻¹ ≠ 0 := inv_ne_zero hone
  have hordw_one : w.ord (1 + u ^ r) = 0 :=
    ord_one_add_of_ord_pos₂ w hur0
      (by rw [AlgebraicCurve.Place.ord_pow]; exact mul_pos (by omega) huw)
  refine ⟨f * ((1 : F) + u ^ r)⁻¹, ?_, ?_⟩
  ·
    have hdiff : f - f * ((1 : F) + u ^ r)⁻¹ = f * u ^ r * ((1 : F) + u ^ r)⁻¹ := by
      have hcancel := mul_inv_cancel₀ hone
      calc f - f * ((1 : F) + u ^ r)⁻¹
          = f * (((1 : F) + u ^ r) * ((1 : F) + u ^ r)⁻¹)
            - f * ((1 : F) + u ^ r)⁻¹ := by rw [hcancel, mul_one]
        _ = f * u ^ r * ((1 : F) + u ^ r)⁻¹ := by ring
    rw [hdiff]
    refine (w.mem_regularPoleSubmodule ωF n _).mpr ?_
    rcases eq_or_ne (w.differentialCoeff ωF) 0 with hdc | hdc
    · rw [hdc, mul_zero, mul_zero]
      exact zero_mem _
    ·
      have hin : 0 ≤ w.ord (w.uniformizer ^ (n + 1) * (f * w.differentialCoeff ωF)) :=
        w.ord_nonneg_of_mem ((w.mem_regularPoleSubmodule ωF (n + 1) f).mp hf)
      rw [w.ord_mul (w.uniformizer_pow_ne_zero _) (mul_ne_zero hf0 hdc),
        w.ord_uniformizer_pow, w.ord_mul hf0 hdc] at hin
      have hX0 : f * u ^ r * ((1 : F) + u ^ r)⁻¹ ≠ 0 :=
        mul_ne_zero (mul_ne_zero hf0 hur0) hinv0
      refine w.mem_of_ord_nonneg
        (mul_ne_zero (w.uniformizer_pow_ne_zero n) (mul_ne_zero hX0 hdc)) ?_
      rw [w.ord_mul (w.uniformizer_pow_ne_zero n) (mul_ne_zero hX0 hdc),
        w.ord_uniformizer_pow, w.ord_mul hX0 hdc,
        w.ord_mul (mul_ne_zero hf0 hur0) hinv0, w.ord_mul hf0 hur0,
        w.ord_inv, hordw_one, AlgebraicCurve.Place.ord_pow]
      have hru : (1 : ℤ) ≤ (r : ℤ) * w.ord u := by
        have huw1 : (1 : ℤ) ≤ w.ord u := by omega
        nlinarith [hr1', huw1]
      push_cast at hin ⊢
      linarith
  ·
    intro w' hw'fib hne
    have hw'S : w' ∈ (v.fiber F).erase w := Finset.mem_erase.mpr ⟨hne, hw'fib⟩
    have hu_neg : w'.ord u < 0 := huS w' hw'S
    refine (w'.mem_regularSubmodule ωF _).mpr ?_
    rcases eq_or_ne (w'.differentialCoeff ωF) 0 with hdc | hdc
    · rw [hdc, mul_zero]
      exact zero_mem _
    · have hre : f * ((1 : F) + u ^ r)⁻¹ * w'.differentialCoeff ωF
          = f * w'.differentialCoeff ωF * ((1 : F) + u ^ r)⁻¹ := by ring
      rw [hre]
      have hfdc : f * w'.differentialCoeff ωF ≠ 0 := mul_ne_zero hf0 hdc
      have hurneg : w'.ord (u ^ r) < 0 := by
        rw [AlgebraicCurve.Place.ord_pow]
        exact mul_neg_of_pos_of_neg (by omega) hu_neg
      have hordw' : w'.ord (1 + u ^ r) = (r : ℤ) * w'.ord u := by
        rw [ord_one_add_of_ord_neg w' hur0 hurneg, AlgebraicCurve.Place.ord_pow]
      refine w'.mem_of_ord_nonneg (mul_ne_zero hfdc hinv0) ?_
      rw [w'.ord_mul hfdc hinv0, w'.ord_inv, hordw']
      have h1 : w'.ord u ≤ -1 := by omega
      have h2 : (r : ℤ) * w'.ord u ≤ (r : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left h1 (by omega)
      have h3 := hrB w' hw'S
      linarith

end RowB
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end ModularCurve.FiberLocalizedPolarApprox
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

set_option maxHeartbeats 6400000
set_option linter.unusedSectionVars false

noncomputable section

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

p2m_open_scoped "Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial"
p2m_open "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberLocalizedPolarApprox"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section Additivity

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [HasCanonicalLocalResidueKStar K F]

theorem kaehlerResidueTermKFam_diagonal_add
    (Rfam : ∀ v : Place K F, v.CanonicalLocalResidueDataK) (ω : Ω[F⁄K])
    (v : Place K F) (g₁ g₂ : F) :
    kaehlerResidueTermKFam Rfam ω (diagonalHom K F (g₁ + g₂)) v
      = kaehlerResidueTermKFam Rfam ω (diagonalHom K F g₁) v
        + kaehlerResidueTermKFam Rfam ω (diagonalHom K F g₂) v := by
  simp only [kaehlerResidueTermKFam_apply, diagonalHom_apply]
  rw [add_mul, map_add, map_add]

theorem kaehlerResidueTermKFam_diagonal_zero
    (Rfam : ∀ v : Place K F, v.CanonicalLocalResidueDataK) (ω : Ω[F⁄K])
    (v : Place K F) :
    kaehlerResidueTermKFam Rfam ω (diagonalHom K F (0 : F)) v = 0 := by
  rw [kaehlerResidueTermKFam_apply, diagonalHom_apply, zero_mul, _root_.map_zero, _root_.map_zero]

end Additivity
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section Engine

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [HasCanonicalLocalResidueKStar K F]
variable {E : Type*} [Field E] [Algebra K E] [HasCanonicalLocalResidueKStar K E]
variable [Algebra E F] [IsScalarTower K E F] [Algebra.IsIntegral E F]
variable [HasLocalResidue K E] [HasLocalResidue K F]

theorem cotraceFiberIdentityK_zero
    [HasPrincipalDivisors K F]
    (RfamF : ∀ w : Place K F, w.CanonicalLocalResidueDataK)
    (RfamE : ∀ v : Place K E, v.CanonicalLocalResidueDataK)
    (ωE : Ω[E⁄K]) (v : Place K E) :
    ∑ w ∈ v.fiber F, kaehlerResidueTermKFam RfamF (kaehlerPullback K F E ωE)
        (diagonalHom K F (0 : F)) w
      = kaehlerResidueTermKFam RfamE ωE (diagonalHom K E (Algebra.trace E F (0 : F))) v := by
  rw [Finset.sum_eq_zero (fun w _ => kaehlerResidueTermKFam_diagonal_zero RfamF _ w),
    _root_.map_zero (Algebra.trace E F), kaehlerResidueTermKFam_diagonal_zero RfamE ωE v]

theorem cotraceFiberIdentityK_add
    [HasPrincipalDivisors K F]
    (RfamF : ∀ w : Place K F, w.CanonicalLocalResidueDataK)
    (RfamE : ∀ v : Place K E, v.CanonicalLocalResidueDataK)
    {ωE : Ω[E⁄K]} (v : Place K E) {g p : F}
    (hg : ∑ w ∈ v.fiber F, kaehlerResidueTermKFam RfamF (kaehlerPullback K F E ωE)
        (diagonalHom K F g) w
      = kaehlerResidueTermKFam RfamE ωE (diagonalHom K E (Algebra.trace E F g)) v)
    (hp : ∑ w ∈ v.fiber F, kaehlerResidueTermKFam RfamF (kaehlerPullback K F E ωE)
        (diagonalHom K F p) w
      = kaehlerResidueTermKFam RfamE ωE (diagonalHom K E (Algebra.trace E F p)) v) :
    ∑ w ∈ v.fiber F, kaehlerResidueTermKFam RfamF (kaehlerPullback K F E ωE)
        (diagonalHom K F (g + p)) w
      = kaehlerResidueTermKFam RfamE ωE (diagonalHom K E (Algebra.trace E F (g + p))) v := by
  calc ∑ w ∈ v.fiber F, kaehlerResidueTermKFam RfamF (kaehlerPullback K F E ωE)
          (diagonalHom K F (g + p)) w
      = ∑ w ∈ v.fiber F,
          (kaehlerResidueTermKFam RfamF (kaehlerPullback K F E ωE) (diagonalHom K F g) w
            + kaehlerResidueTermKFam RfamF (kaehlerPullback K F E ωE)
                (diagonalHom K F p) w) :=
        Finset.sum_congr rfl fun w _ =>
          kaehlerResidueTermKFam_diagonal_add RfamF (kaehlerPullback K F E ωE) w g p
    _ = (∑ w ∈ v.fiber F, kaehlerResidueTermKFam RfamF (kaehlerPullback K F E ωE)
            (diagonalHom K F g) w)
          + ∑ w ∈ v.fiber F, kaehlerResidueTermKFam RfamF (kaehlerPullback K F E ωE)
              (diagonalHom K F p) w :=
        Finset.sum_add_distrib
    _ = kaehlerResidueTermKFam RfamE ωE (diagonalHom K E (Algebra.trace E F g)) v
          + kaehlerResidueTermKFam RfamE ωE (diagonalHom K E (Algebra.trace E F p)) v := by
        rw [hg, hp]
    _ = kaehlerResidueTermKFam RfamE ωE
          (diagonalHom K E (Algebra.trace E F g + Algebra.trace E F p)) v :=
        (kaehlerResidueTermKFam_diagonal_add RfamE ωE v _ _).symm
    _ = kaehlerResidueTermKFam RfamE ωE
          (diagonalHom K E (Algebra.trace E F (g + p))) v := by
        rw [← map_add]

theorem cotraceFiberIdentityK_of_uniform_layer
    [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]
    (RfamF : ∀ w : Place K F, w.CanonicalLocalResidueDataK)
    (RfamE : ∀ v : Place K E, v.CanonicalLocalResidueDataK)
    {ωE : Ω[E⁄K]} (hωE : ωE ≠ 0) (hgen : kaehlerPullback K F E ωE ≠ 0)
    (hA' : ∀ (v : Place K E) (p : F),
        (∀ w₁ ∈ v.fiber F, ∀ w₂ ∈ v.fiber F,
          p ∉ w₁.regularSubmodule (kaehlerPullback K F E ωE) →
          p ∉ w₂.regularSubmodule (kaehlerPullback K F E ωE) → w₁ = w₂) →
        ∑ w ∈ v.fiber F, kaehlerResidueTermKFam RfamF (kaehlerPullback K F E ωE)
            (diagonalHom K F p) w
          = kaehlerResidueTermKFam RfamE ωE (diagonalHom K E (Algebra.trace E F p)) v)
    (hB : CotraceFiberLocalizedPolarApprox K F E)
    (v : Place K E) :
    ∀ (N : ℕ) (f : F),
      (∀ w ∈ v.fiber F, f ∈ w.regularPoleSubmodule (kaehlerPullback K F E ωE) N) →
      ∑ w ∈ v.fiber F, kaehlerResidueTermKFam RfamF (kaehlerPullback K F E ωE)
          (diagonalHom K F f) w
        = kaehlerResidueTermKFam RfamE ωE (diagonalHom K E (Algebra.trace E F f)) v := by
  intro N
  induction N with
  | zero =>
    intro f hf
    refine hA' v f ?_
    intro w₁ hw₁ w₂ hw₂ hp₁ hp₂
    exfalso
    have hreg := hf w₁ hw₁
    rw [Place.regularPoleSubmodule_zero] at hreg
    exact hp₁ hreg
  | succ N ih =>
    intro f hf
    classical

    choose! q hq1 hq2 using fun (w : Place K F) (hw : w ∈ v.fiber F) =>
      hB hωE hgen v w hw N f (hf w hw)

    have hrem : ∀ w₀ ∈ v.fiber F,
        f - ∑ w ∈ v.fiber F, q w
          ∈ w₀.regularPoleSubmodule (kaehlerPullback K F E ωE) N := by
      intro w₀ hw₀
      have hsplit : ∑ w ∈ v.fiber F, q w
          = q w₀ + ∑ w ∈ (v.fiber F).erase w₀, q w :=
        (Finset.add_sum_erase _ q hw₀).symm
      have heq : f - ∑ w ∈ v.fiber F, q w
          = (f - q w₀) - ∑ w ∈ (v.fiber F).erase w₀, q w := by
        rw [hsplit]; ring
      rw [heq]
      refine Submodule.sub_mem _ (hq1 w₀ hw₀) (Submodule.sum_mem _ ?_)
      intro w hw
      have hwfib : w ∈ v.fiber F := Finset.mem_of_mem_erase hw
      have hwne : w ≠ w₀ := Finset.ne_of_mem_erase hw
      have hq_reg : q w ∈ w₀.regularSubmodule (kaehlerPullback K F E ωE) :=
        hq2 w hwfib w₀ hw₀ (Ne.symm hwne)
      rw [← Place.regularPoleSubmodule_zero] at hq_reg
      exact w₀.regularPoleSubmodule_mono _ (Nat.zero_le N) hq_reg

    have hrem_ident := ih (f - ∑ w ∈ v.fiber F, q w) hrem

    have happrox_ident : ∀ w ∈ v.fiber F,
        ∑ w' ∈ v.fiber F, kaehlerResidueTermKFam RfamF (kaehlerPullback K F E ωE)
            (diagonalHom K F (q w)) w'
          = kaehlerResidueTermKFam RfamE ωE
              (diagonalHom K E (Algebra.trace E F (q w))) v := by
      intro w hw
      refine hA' v (q w) ?_
      intro w₁ hw₁ w₂ hw₂ hp₁ hp₂
      have h₁ : w₁ = w := by
        by_contra hne
        exact hp₁ (hq2 w hw w₁ hw₁ hne)
      have h₂ : w₂ = w := by
        by_contra hne
        exact hp₂ (hq2 w hw w₂ hw₂ hne)
      rw [h₁, h₂]

    have hsum_ident :
        ∑ w' ∈ v.fiber F, kaehlerResidueTermKFam RfamF (kaehlerPullback K F E ωE)
            (diagonalHom K F (∑ w ∈ v.fiber F, q w)) w'
          = kaehlerResidueTermKFam RfamE ωE
              (diagonalHom K E (Algebra.trace E F (∑ w ∈ v.fiber F, q w))) v :=
      Finset.sum_induction q
        (fun x => ∑ w' ∈ v.fiber F, kaehlerResidueTermKFam RfamF (kaehlerPullback K F E ωE)
            (diagonalHom K F x) w'
          = kaehlerResidueTermKFam RfamE ωE (diagonalHom K E (Algebra.trace E F x)) v)
        (fun a b ha hb => cotraceFiberIdentityK_add RfamF RfamE v ha hb)
        (cotraceFiberIdentityK_zero RfamF RfamE ωE v)
        happrox_ident

    have hcombined := cotraceFiberIdentityK_add RfamF RfamE v hrem_ident hsum_ident
    rwa [sub_add_cancel] at hcombined

theorem fiberKaehlerCotraceResidueIdentityK_of_localized_approx
    (hA : CotraceResidueIdentityOnFiberLocalizedK K F E)
    (hB : CotraceFiberLocalizedPolarApprox K F E) :
    FiberKaehlerCotraceResidueIdentityK K F E := by
  intro instE instF RfamF ωE hωE hgen
  obtain ⟨RfamE, hA'⟩ := hA RfamF hωE hgen
  refine ⟨RfamE, fun v f => ?_⟩
  classical

  choose nfun hnfun using fun w : Place K F =>
    w.exists_mem_regularPoleSubmodule (kaehlerPullback K F E ωE) f

  refine cotraceFiberIdentityK_of_uniform_layer RfamF RfamE hωE hgen hA' hB v
    (∑ w ∈ v.fiber F, nfun w) f (fun w hw => ?_)
  exact w.regularPoleSubmodule_mono _
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw) (hnfun w)

end Engine
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section RowBDischarged

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [HasCanonicalLocalResidueKStar K F]
variable {E : Type*} [Field E] [Algebra K E] [HasCanonicalLocalResidueKStar K E]
variable [Algebra E F] [IsScalarTower K E F] [Algebra.IsIntegral E F]
variable [HasLocalResidue K E] [HasLocalResidue K F]

theorem fiberKaehlerCotraceResidueIdentityK_of_localized
    (hA : CotraceResidueIdentityOnFiberLocalizedK K F E) :
    FiberKaehlerCotraceResidueIdentityK K F E :=
  fiberKaehlerCotraceResidueIdentityK_of_localized_approx hA
    (cotraceFiberLocalizedPolarApprox_holds K F E)

end RowBDischarged
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section CompositeRatFunc

variable {K F : Type*} [Field K] [IsAlgClosed K] [DecidableEq (RatFunc K)]
variable [Field F] [Algebra K F] [HasCanonicalLocalResidueKStar K F]
variable [HasCanonicalDivisor (K := K) (F := F)] [∀ w : Place K F, w.DCoordGenerates]
variable [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
variable [Algebra.IsIntegral (RatFunc K) F] [HasLocalResidue K F]

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (dX)
theorem residueTheoremK_of_localizedCotraceIdentity_isAlgClosed
    [HasPrincipalDivisors K F]
    (hgen : kaehlerPullback K F (RatFunc K) (dX K) ≠ 0)
    (hA : CotraceResidueIdentityOnFiberLocalizedK K F (RatFunc K)) :
    ResidueTheoremK K F :=
  residueTheoremK_of_cotraceResidueIdentityK_ratFunc_isAlgClosed hgen
    (fiberKaehlerCotraceResidueIdentityK_of_localized hA)

end CompositeRatFunc
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

set_option maxHeartbeats 6400000
set_option linter.unusedSectionVars false

noncomputable section

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

p2m_open_scoped "Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial"
p2m_open "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.CotraceResidueComparison"

section CanonicalLocalResidueData

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [HasCanonicalLocalResidueKStar K F]

theorem kaehlerResidueTermKFam_dataKStar (ω : Ω[F⁄K]) (α : Place K F → F) (v : Place K F) :
    kaehlerResidueTermKFam (HasCanonicalLocalResidueKStar.dataKStar) ω α v
      = kaehlerResidueTerm ω α v := rfl

theorem kaehlerResidueTermKFam_eq_of_subsingleton
    (Rfam : ∀ v : Place K F, v.CanonicalLocalResidueDataK) (ω : Ω[F⁄K]) (α : Place K F → F)
    (v : Place K F) (hsub : Subsingleton v.CanonicalLocalResidueDataK) :
    kaehlerResidueTermKFam Rfam ω α v = kaehlerResidueTerm ω α v := by
  have hR : Rfam v = HasCanonicalLocalResidueKStar.dataKStar v := hsub.elim _ _
  rw [kaehlerResidueTermKFam_apply, hR]
  rfl

end CanonicalLocalResidueData
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section AlgClosedSurj

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace Place p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring isPrincipalIdealRing' mk uniformizer mem_of_eval_monic_eq_zero mem_maximalIdeal_iff_ord_pos ord_prod" end Place
namespace Place
p2m_open_scoped "AlgebraicCurve.Place" in
private theorem _root_.AlgebraicCurve.Place.surjective_algebraMap_residueField_of_isAlgClosed_of_finiteResidue
    [IsAlgClosed K] (v : Place K F) [v.FiniteResidue] :
    Function.Surjective (algebraMap K v.ResidueField) := by
  have : Module.Finite K v.ResidueField := Place.FiniteResidue.finite
  have : Algebra.IsIntegral K v.ResidueField := Algebra.IsIntegral.of_finite K v.ResidueField
  exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)
    (K := v.ResidueField)).surjective

end Place
p2m_export "AlgebraicCurve" "Place.surjective_algebraMap_residueField_of_isAlgClosed_of_finiteResidue"
namespace Place
p2m_open_scoped "AlgebraicCurve.Place" in
private theorem _root_.AlgebraicCurve.Place.subsingleton_canonicalLocalResidueDataK_of_isAlgClosed_of_finiteResidue
    [IsAlgClosed K] (v : Place K F) [v.FiniteResidue] :
    Subsingleton v.CanonicalLocalResidueDataK :=
  v.subsingleton_canonicalLocalResidueDataK_of_surj
    v.surjective_algebraMap_residueField_of_isAlgClosed_of_finiteResidue

end Place
p2m_export "AlgebraicCurve" "Place.subsingleton_canonicalLocalResidueDataK_of_isAlgClosed_of_finiteResidue"
end AlgClosedSurj
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section SubsingletonBridge

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [HasCanonicalLocalResidueKStar K F]
variable {E : Type*} [Field E] [Algebra K E] [HasCanonicalLocalResidueKStar K E]
variable [Algebra E F] [IsScalarTower K E F] [Algebra.IsIntegral E F]

theorem cotraceResidueIdentityOnFiberLocalizedK_of_committed
    (hsubF : ∀ w : Place K F, Subsingleton w.CanonicalLocalResidueDataK)
    (h : CotraceResidueIdentityOnFiberLocalized K F E) :
    CotraceResidueIdentityOnFiberLocalizedK K F E := by
  intro _ _ RfamF ωE hωE hgen
  refine ⟨HasCanonicalLocalResidueKStar.dataKStar, fun v p hloc => ?_⟩
  calc ∑ w ∈ v.fiber F, kaehlerResidueTermKFam RfamF (kaehlerPullback K F E ωE)
          (diagonalHom K F p) w
      = ∑ w ∈ v.fiber F, kaehlerResidueTerm (kaehlerPullback K F E ωE)
          (diagonalHom K F p) w := by
        refine Finset.sum_congr rfl fun w _ => ?_
        exact kaehlerResidueTermKFam_eq_of_subsingleton RfamF _ _ w (hsubF w)
    _ = kaehlerResidueTerm ωE (diagonalHom K E (Algebra.trace E F p)) v :=
        h hωE hgen v p hloc
    _ = kaehlerResidueTermKFam (HasCanonicalLocalResidueKStar.dataKStar) ωE
          (diagonalHom K E (Algebra.trace E F p)) v :=
        (kaehlerResidueTermKFam_dataKStar ωE _ v).symm

end SubsingletonBridge
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

set_option maxHeartbeats 6400000
set_option linter.unusedSectionVars false

noncomputable section

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

p2m_open_scoped "Polynomial FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Polynomial"
p2m_open "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField"
open ModularCurve.CotraceResidueComparison ModularCurve.CohenCoefficientField
open Modularity.TraceSemilinearity

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section KaehlerPullbackSmul

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]

theorem kaehlerPullback_smul (g : E) (ωE : Ω[E⁄K]) :
    kaehlerPullback K F E (g • ωE) = (algebraMap E F g) • kaehlerPullback K F E ωE := by
  show (KaehlerDifferential.map K K E F) (g • ωE)
    = (algebraMap E F g) • (KaehlerDifferential.map K K E F) ωE
  rw [LinearMap.map_smul, algebra_compatible_smul F g]

end KaehlerPullbackSmul
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

set_option maxHeartbeats 6400000
set_option linter.unusedSectionVars false

noncomputable section

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.CohenCoefficientField"
open ModularCurve.CotraceResidueComparison

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section FiberKaehlerCotraceIdentityWire

variable (K F : Type*) [Field K] [Field F] [Algebra K F] [HasCanonicalLocalResidueKStar K F]
variable (E : Type*) [Field E] [Algebra K E] [HasCanonicalLocalResidueKStar K E]
variable [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]

theorem cotraceResidueIdentityOnFiberLocalized_of_kaehlerCotrace
    (h : FiberKaehlerCotraceResidueIdentity K F E) :
    CotraceResidueIdentityOnFiberLocalized K F E := by
  intro _ _ ωE hωE hgen v p _
  exact h hωE hgen v p

end FiberKaehlerCotraceIdentityWire
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section FiberKaehlerCotraceTheorem

variable {K F : Type*} [Field K] [IsAlgClosed K] [DecidableEq (RatFunc K)]
variable [Field F] [Algebra K F] [HasCanonicalLocalResidueKStar K F]
variable [HasCanonicalDivisor (K := K) (F := F)] [∀ w : Place K F, w.DCoordGenerates]
variable [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
variable [Algebra.IsIntegral (RatFunc K) F] [Module.Finite (RatFunc K) F]
variable [HasLocalResidue K F]
variable [∀ w : Place K F, w.FiniteResidue]

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (dX)
theorem residueTheoremK_of_fiberKaehlerCotraceResidueIdentity_ratFunc_isAlgClosed
    [HasPrincipalDivisors K F]
    (hgen : kaehlerPullback K F (RatFunc K) (dX K) ≠ 0)
    (hyp165 : FiberKaehlerCotraceResidueIdentity K F (RatFunc K)) :
    ResidueTheoremK K F :=
  residueTheoremK_of_localizedCotraceIdentity_isAlgClosed hgen
    (cotraceResidueIdentityOnFiberLocalizedK_of_committed
      (fun w => w.subsingleton_canonicalLocalResidueDataK_of_isAlgClosed_of_finiteResidue)
      (cotraceResidueIdentityOnFiberLocalized_of_kaehlerCotrace K F (RatFunc K)
        hyp165))

end FiberKaehlerCotraceTheorem
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberLocalizedPolarApprox AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain"

noncomputable section

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

section LocalResidueCompletion

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

variable [HasCanonicalLocalResidueKStar K E]

open FermatProofs.S_AlgebraicCurve_tateAgreement.AlgebraicCurve (localResidueOnCompletion_add localResidueOnCompletion_algebraMap)
theorem localResidueOnCompletion_sum (v : Place K E) {ι : Type*}
    (s : Finset ι) (f : ι → v.adicCompletion) :
    localResidueOnCompletion v (∑ i ∈ s, f i)
      = ∑ i ∈ s, localResidueOnCompletion v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [show (0 : v.adicCompletion) = algebraMap E v.adicCompletion 0 from (_root_.map_zero _).symm,
      localResidueOnCompletion_algebraMap, _root_.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, localResidueOnCompletion_add, ih,
      Finset.sum_insert ha]

end LocalResidueCompletion
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

set_option maxHeartbeats 6400000
set_option linter.unusedSectionVars false

noncomputable section

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberLocalizedPolarApprox FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

section ChainRule

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Nontrivial Ω[F⁄K]]

p2m_open_scoped "AlgebraicCurve.Place" in
theorem Place.differentialCoeff_kaehlerPullback [Nontrivial Ω[E⁄K]]
    (v : Place K E) [v.DCoordGenerates] (w : Place K F) [w.DCoordGenerates]
    (ωE : Ω[E⁄K]) :
    w.differentialCoeff (kaehlerPullback K F E ωE)
      = algebraMap E F (v.differentialCoeff ωE)
        * w.differentialCoeff (kaehlerPullback K F E v.dCoord) := by
  conv_lhs => rw [← v.differentialCoeff_smul_dCoord ωE,
    kaehlerPullback_smul, w.differentialCoeff_smul]

variable [Algebra.IsIntegral E F]

end ChainRule
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

set_option maxHeartbeats 6400000
set_option linter.unusedSectionVars false

noncomputable section

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

p2m_open "FunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.FunctionField KaehlerDifferential FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.KaehlerDifferential FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberLocalizedPolarApprox"

section OmegaShift

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [HasCanonicalLocalResidueKStar K F]
variable [Nontrivial Ω[F⁄K]]

theorem kaehlerResidueTerm_kaehlerPullback_diagonal_eq_dCoord_shift
    [Nontrivial Ω[E⁄K]] (v : Place K E) [v.DCoordGenerates]
    (w : Place K F) [w.DCoordGenerates] (ωE : Ω[E⁄K]) (g : F) :
    kaehlerResidueTerm (kaehlerPullback K F E ωE) (diagonalHom K F g) w
      = kaehlerResidueTerm (kaehlerPullback K F E v.dCoord)
          (diagonalHom K F (g * algebraMap E F (v.differentialCoeff ωE))) w := by
  unfold kaehlerResidueTerm
  congr 2
  show g * w.differentialCoeff (kaehlerPullback K F E ωE)
    = g * algebraMap E F (v.differentialCoeff ωE)
        * w.differentialCoeff (kaehlerPullback K F E v.dCoord)
  rw [Place.differentialCoeff_kaehlerPullback v w ωE, mul_assoc]

variable [HasCanonicalLocalResidueKStar K E]

end OmegaShift
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.FunctionField KaehlerDifferential FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.KaehlerDifferential"
open ModularCurve.FiberLocalizedPolarApprox

noncomputable section

namespace ModularCurve
namespace ResidueTraceCompletion
p2m_open "ModularCurve.ResidueTraceCompletion ModularCurve"

section CompletionTraceAtLinear

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F] [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]
variable [FiniteDimensional E F]

open FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place (completionTrace_extension_apply)
theorem completionTraceF'_mul_algebraMap (w : Place K F) (g : F) (c : E) :
    placeCompletionTraceOnField E w (g * algebraMap E F c)
      = placeCompletionTraceOnField E w g
          * algebraMap E (w.restrict E).adicCompletion c := by
  rw [completionTrace_extension_apply, completionTrace_extension_apply, map_mul,
    placeCompletionComap_algebraMap_algebraMap E w c,
    mul_comm (algebraMap F w.adicCompletion g) _, ← Algebra.smul_def,
    LinearMap.map_smul, smul_eq_mul, mul_comm]

theorem completionTraceAt_mul_algebraMap
    (v : Place K E) (w : Place K F) (hw : w ∈ v.fiber F) (g : F) (c : E) :
    completionTraceAtPlace v w hw (g * algebraMap E F c)
      = completionTraceAtPlace v w hw g * algebraMap E v.adicCompletion c := by
  have hv : w.restrict E = v := Place.mem_fiber.mp hw
  subst hv
  show (Place.mem_fiber.mp hw ▸ placeCompletionTraceOnField E w (g * algebraMap E F c))
    = (Place.mem_fiber.mp hw ▸ placeCompletionTraceOnField E w g)
        * algebraMap E (w.restrict E).adicCompletion c

  rw [completionTraceF'_mul_algebraMap w g c]

end CompletionTraceAtLinear
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end ModularCurve.ResidueTraceCompletion
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

set_option maxHeartbeats 1600000

namespace FLT
namespace CrossPlaceTraceDecomposition

p2m_open_scoped "NumberField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.NumberField TensorProduct FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.TensorProduct"
open FLT.PlaceCompletionType
open FLT.CompletionAlgebraWireStructure
open FLT.CompletionFiniteDimensional

theorem x3x_trace_pi (R : Type*) [CommRing R] {ι : Type*} [Fintype ι]
    (S : ι → Type*) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    [∀ i, Module.Free R (S i)] [∀ i, Module.Finite R (S i)]
    (x : ∀ i, S i) :
    Algebra.trace R (∀ i, S i) x = ∑ i, Algebra.trace R (S i) (x i) := by
  have _em := Classical.em
  classical
  let b : ∀ i, Module.Basis (Module.Free.ChooseBasisIndex R (S i)) R (S i) :=
    fun i => Module.Free.chooseBasis R (S i)
  have key : Algebra.leftMulMatrix (Pi.basis b) x
      = Matrix.blockDiagonal' (fun i => Algebra.leftMulMatrix (b i) (x i)) := by
    refine Matrix.ext fun ji ji' => ?_
    obtain ⟨i, j⟩ := ji
    obtain ⟨i', j'⟩ := ji'
    rcases eq_or_ne i i' with rfl | hne
    · rw [Matrix.blockDiagonal'_apply_eq, Algebra.leftMulMatrix_eq_repr_mul,
        Algebra.leftMulMatrix_eq_repr_mul, Pi.basis_apply, Pi.basis_repr]
      have hx : (x * Pi.single i (b i j')) i = x i * b i j' := by
        simp
      rw [hx]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne,
        Algebra.leftMulMatrix_eq_repr_mul, Pi.basis_apply, Pi.basis_repr]
      have hx : (x * Pi.single i' (b i' j')) i = 0 := by
        simp [Pi.single_eq_of_ne hne]
      rw [hx]
      simp
  rw [Algebra.trace_eq_matrix_trace (Pi.basis b), key,
    Matrix.trace_blockDiagonal']
  exact Finset.sum_congr rfl fun i _ =>
    (Algebra.trace_eq_matrix_trace (b i) (x i)).symm

theorem x3x_trace_baseChange (R A B : Type*) [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] [Module.Free R B]
    [Module.Finite R B] (b : B) :
    Algebra.trace A (A ⊗[R] B) ((1 : A) ⊗ₜ[R] b)
      = algebraMap R A (Algebra.trace R B b) := by
  have _em := Classical.em
  have h := LinearMap.trace_baseChange (Algebra.lmul R B b) A
  rw [Algebra.baseChange_lmul] at h
  exact h

theorem x3x_trace_decomposition_of_prod_iso (R A B : Type*)
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Module.Free R B] [Module.Finite R B] {ι : Type*} [Fintype ι]
    (S : ι → Type*) [∀ i, CommRing (S i)] [∀ i, Algebra A (S i)]
    [∀ i, Module.Free A (S i)] [∀ i, Module.Finite A (S i)]
    (e : (A ⊗[R] B) ≃ₐ[A] ∀ i, S i) (b : B) :
    algebraMap R A (Algebra.trace R B b)
      = ∑ i, Algebra.trace A (S i) (e ((1 : A) ⊗ₜ[R] b) i) := by
  have _em := Classical.em
  rw [← x3x_trace_baseChange R A B b,
    ← Algebra.trace_eq_of_algEquiv e ((1 : A) ⊗ₜ[R] b),
    x3x_trace_pi A S]

end FLT.CrossPlaceTraceDecomposition
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain TensorProduct FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.TensorProduct"
open AlgebraicCurve.ResidueFieldTraceCompat

noncomputable section

namespace ModularCurve
namespace FiberCompletionSemilocal
p2m_open "ModularCurve"

section FiberAlgebra

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F] [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]

attribute [local instance] FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal.fiberCompletionSemilocal_instAlgebraFiberCompletion

attribute [local instance] FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal.fiberCompletionSemilocal_instIsScalarTowerFiberCompletion

scoped instance finiteDimensional_fiber_adicCompletion [FiniteDimensional E F]
    (v : Place K E) (w' : v.fiber F) :
    FiniteDimensional v.adicCompletion w'.1.adicCompletion := by
  rcases w' with ⟨w', hw'⟩
  have hv : w'.restrict E = v := Place.mem_fiber.mp hw'
  subst hv
  exact finiteDimensional_adicCompletion E w'

end FiberAlgebra
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section SemilocalDiag

variable {K : Type*} (F : Type*) [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F] [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]

attribute [local simp] FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal.completionSemilocalComponent_tmul

attribute [local instance] FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal.fiberCompletionSemilocal_instAlgebraFiberCompletion
open FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal (completionSemilocalComponent)
def completionSemilocalDiag (v : Place K E) :
    v.adicCompletion ⊗[E] F →ₐ[v.adicCompletion]
      ((w' : v.fiber F) → w'.1.adicCompletion) :=
  Pi.algHom v.adicCompletion _ (completionSemilocalComponent F v)

variable {F}

@[scoped simp]
theorem completionSemilocalDiag_apply (v : Place K E) (x : v.adicCompletion ⊗[E] F)
    (w' : v.fiber F) :
    completionSemilocalDiag F v x w' = completionSemilocalComponent F v w' x := rfl

open FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal (completionSemilocalComponent_tmul)
theorem completionSemilocalDiag_one_tmul (v : Place K E) (g : F) (w' : v.fiber F) :
    completionSemilocalDiag F v ((1 : v.adicCompletion) ⊗ₜ[E] g) w'
      = algebraMap F w'.1.adicCompletion g := by
  rw [completionSemilocalDiag_apply, completionSemilocalComponent_tmul,
    map_one, one_mul]

end SemilocalDiag
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section Mint

variable (K F : Type*) [Field K] [Field F] [Algebra K F]
variable (E : Type*) [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]

attribute [local instance] FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal.fiberCompletionSemilocal_instAlgebraFiberCompletion
def CompletionSemilocalBijective : Prop :=
  ∀ [HasPrincipalDivisors K E] [HasPrincipalDivisors K F] [FiniteDimensional E F]
    (v : Place K E),
    Function.Bijective (completionSemilocalDiag (K := K) (E := E) F v)

end Mint
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section SemilocalStatements

variable (K F : Type*) [Field K] [Field F] [Algebra K F]
variable (E : Type*) [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]

attribute [local instance] FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal.fiberCompletionSemilocal_instAlgebraFiberCompletion
open FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal (completionSemilocalComponent)
def SemilocalDistinctKernels : Prop :=
  ∀ [HasPrincipalDivisors K E] [HasPrincipalDivisors K F] [FiniteDimensional E F]
    (v : Place K E) (w' w'' : v.fiber F), w' ≠ w'' →
    RingHom.ker (completionSemilocalComponent (K := K) (E := E) F v w').toRingHom
      ≠ RingHom.ker (completionSemilocalComponent (K := K) (E := E) F v w'').toRingHom

def FinrankCompletionEqRamificationInertia : Prop :=
  ∀ [HasPrincipalDivisors K E] [HasPrincipalDivisors K F] [FiniteDimensional E F]
    (v : Place K E) (w' : v.fiber F),
    (Module.finrank v.adicCompletion w'.1.adicCompletion : ℤ)
      = (w'.1.ramificationIndex E : ℤ) * (w'.1.inertiaDeg E : ℤ)

end SemilocalStatements
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section SemilocalBijectivity

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]

attribute [local instance] FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal.fiberCompletionSemilocal_instAlgebraFiberCompletion
open FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal (completionSemilocalComponent completionSemilocalComponent_surjective)
scoped instance ker_semilocalComponent_isMaximal
    [HasPrincipalDivisors K E] [HasPrincipalDivisors K F] [FiniteDimensional E F]
    (v : Place K E) (w' : v.fiber F) :
    (RingHom.ker (completionSemilocalComponent F v w').toRingHom).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (completionSemilocalComponent F v w').toRingHom
    (completionSemilocalComponent_surjective v w')

theorem completionSemilocalDiag_surjective_of_distinctKernels
    [HasPrincipalDivisors K E] [HasPrincipalDivisors K F] [FiniteDimensional E F]
    (hdist : SemilocalDistinctKernels K F E) (v : Place K E) :
    Function.Surjective (completionSemilocalDiag F v) := by
  classical
  intro y
  let m : v.fiber F → Ideal (v.adicCompletion ⊗[E] F) :=
    fun w' => RingHom.ker (completionSemilocalComponent F v w').toRingHom
  have : ∀ w', (m w').IsMaximal :=
    ker_semilocalComponent_isMaximal v
  have hcop : Pairwise (Function.onFun IsCoprime m) := fun i j hij =>
    Ideal.isCoprime_of_isMaximal (I := m i) (J := m j) (hdist v i j hij)
  choose xw hxw using fun w' => completionSemilocalComponent_surjective v w' (y w')
  obtain ⟨xbar, hxbar⟩ :=
    Ideal.quotientInfToPiQuotient_surj hcop (fun w' => Ideal.Quotient.mk (m w') (xw w'))
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
  refine ⟨x, funext fun w' => ?_⟩
  show completionSemilocalComponent F v w' x = y w'
  have hcomp : Ideal.Quotient.mk (m w') x = Ideal.Quotient.mk (m w') (xw w') := by
    have := congrFun hxbar w'
    rwa [Ideal.quotientInfToPiQuotient_mk' m x w'] at this
  have hmod : x - xw w' ∈ m w' := Ideal.Quotient.eq.mp hcomp
  have hzero : completionSemilocalComponent F v w' (x - xw w') = 0 := hmod
  rw [map_sub, sub_eq_zero] at hzero
  rw [hzero, hxw w']

attribute [local instance] FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal.fiberCompletionSemilocal_instModuleFiberCompletion

theorem completionSemilocalBijective_of_distinctKernels_finrank
    [Algebra.IsSeparable E F]
    (hdist : SemilocalDistinctKernels K F E)
    (hef : FinrankCompletionEqRamificationInertia K F E) :
    CompletionSemilocalBijective K F E := by
  intro _ _ _ v
  have hsurj := completionSemilocalDiag_surjective_of_distinctKernels hdist v
  refine ⟨?_, hsurj⟩

  let srPi : Semiring ((w' : v.fiber F) → w'.1.adicCompletion) := inferInstance
  let algPi : Algebra v.adicCompletion ((w' : v.fiber F) → w'.1.adicCompletion) :=
    inferInstance
  let modPi : Module v.adicCompletion ((w' : v.fiber F) → w'.1.adicCompletion) :=
    @Algebra.toModule _ _ _ srPi algPi

  have hdimcod : Module.finrank v.adicCompletion ((w' : v.fiber F) → w'.1.adicCompletion)
      = Module.finrank E F := by
    have hpi : (Module.finrank v.adicCompletion ((w' : v.fiber F) → w'.1.adicCompletion) : ℕ)
        = ∑ w' : v.fiber F, Module.finrank v.adicCompletion w'.1.adicCompletion := by
      convert Module.finrank_pi_fintype v.adicCompletion using 2 <;>
        exact fun i => inferInstance
    rw [hpi]
    have hsum := Place.sum_ramificationIndex_mul_inertiaDeg (K := K) (F := E) (F' := F) v
    rw [← Nat.cast_inj (R := ℤ), Nat.cast_sum]
    calc ∑ w' : v.fiber F,
          ((Module.finrank v.adicCompletion w'.1.adicCompletion : ℤ))
        = ∑ w' : v.fiber F,
            ((w'.1.ramificationIndex E : ℤ) * (w'.1.inertiaDeg E : ℤ)) :=
          Finset.sum_congr rfl fun w' _ => hef v w'
      _ = ∑ w' ∈ v.fiber F,
            ((w'.ramificationIndex E : ℤ) * (w'.inertiaDeg E : ℤ)) :=
          Finset.sum_attach (v.fiber F)
            (fun w => (w.ramificationIndex E : ℤ) * (w.inertiaDeg E : ℤ))
      _ = (Module.finrank E F : ℤ) := hsum
  have hdimdom : Module.finrank v.adicCompletion (v.adicCompletion ⊗[E] F)
      = Module.finrank E F := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul]
  have hsurj' : Function.Surjective
      (completionSemilocalDiag F v).toLinearMap := hsurj

  have fdPi : FiniteDimensional v.adicCompletion
      ((w' : v.fiber F) → w'.1.adicCompletion) := inferInstance
  exact (@LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    v.adicCompletion (v.adicCompletion ⊗[E] F) _ _ _
    ((w' : v.fiber F) → w'.1.adicCompletion) _ modPi _ fdPi
    (hdimdom.trans hdimcod.symm)
    (completionSemilocalDiag F v).toLinearMap).mpr hsurj'

end SemilocalBijectivity
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

section Headline

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]

open FLT.CrossPlaceTraceDecomposition

attribute [local instance] FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal.fiberCompletionSemilocal_instAlgebraFiberCompletion
theorem trace_algebraMap_eq_completionTraceAt
    [HasPrincipalDivisors K E] [HasPrincipalDivisors K F] [FiniteDimensional E F]
    (v : Place K E) (w' : v.fiber F) (g : F) :
    Algebra.trace v.adicCompletion w'.1.adicCompletion (algebraMap F w'.1.adicCompletion g)
      = AlgebraicCurve.completionTraceAtPlace v w'.1 w'.2 g := by
  rcases w' with ⟨w', hw'⟩
  have hv : w'.restrict E = v := Place.mem_fiber.mp hw'
  subst hv
  rfl

attribute [local instance] FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal.fiberCompletionSemilocal_instModuleFiberCompletion
set_option maxHeartbeats 6400000 in

theorem completionTraceSum_of_semilocalBij
    (hbij : CompletionSemilocalBijective K F E) :
    AlgebraicCurve.CompletionTraceSumFormula K F E := by
  classical
  intro _ _ _ v g
  let e : v.adicCompletion ⊗[E] F ≃ₐ[v.adicCompletion]
      ((w' : v.fiber F) → w'.1.adicCompletion) :=
    AlgEquiv.ofBijective (completionSemilocalDiag F v) (hbij v)
  rw [x3x_trace_decomposition_of_prod_iso E v.adicCompletion F
        (fun w' : v.fiber F => w'.1.adicCompletion) e g]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [show e ((1 : v.adicCompletion) ⊗ₜ[E] g) w'
      = completionSemilocalDiag F v ((1 : v.adicCompletion) ⊗ₜ[E] g) w' from rfl,
    completionSemilocalDiag_one_tmul,
    trace_algebraMap_eq_completionTraceAt]

theorem completionTraceSumFormula_of_distinctKernels_finrank
    [Algebra.IsSeparable E F]
    (hdist : SemilocalDistinctKernels K F E)
    (hef : FinrankCompletionEqRamificationInertia K F E) :
    AlgebraicCurve.CompletionTraceSumFormula K F E :=
  completionTraceSum_of_semilocalBij
    (completionSemilocalBijective_of_distinctKernels_finrank hdist hef)

end Headline
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end ModularCurve.FiberCompletionSemilocal
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"

section
section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 3200000
set_option linter.unusedSectionVars false

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place IsDedekindDomain FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsDedekindDomain TensorProduct FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.TensorProduct IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing"
p2m_open_scoped "AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place Valued FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Valued NNReal FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.NNReal WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero"

noncomputable section

namespace ModularCurve
namespace FiberCompletionSeparable
p2m_open "ModularCurve"

open ModularCurve.FiberCompletionSemilocal

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"

section DistinctKernels

p2m_open_scoped "Valued FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Valued NNReal FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.NNReal WithZero FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.WithZero"

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]

open FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place (placeCompletionAbsoluteValue_extends)
theorem spectralNorm_eq_absoluteValue [FiniteDimensional E F]
    (w' : Place K F) (y : w'.adicCompletion) :
    letI := placeCompletionRankOne (w'.restrict E)
    letI : NontriviallyNormedField (w'.restrict E).adicCompletion :=
      Valued.toNontriviallyNormedField (w'.restrict E).adicCompletion ℤᵐ⁰
    spectralNorm (w'.restrict E).adicCompletion w'.adicCompletion y
      = placeCompletionAbsoluteValue E w' y := by
  let := placeCompletionRankOne (w'.restrict E)
  let : NontriviallyNormedField (w'.restrict E).adicCompletion :=
    Valued.toNontriviallyNormedField (w'.restrict E).adicCompletion ℤᵐ⁰
  have : IsUltrametricDist (w'.restrict E).adicCompletion :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (fun a b => Valuation.norm_add_le Valued.v a b)
  have : Algebra.IsAlgebraic (w'.restrict E).adicCompletion w'.adicCompletion :=
    Algebra.IsAlgebraic.of_finite _ _
  exact (spectralNorm_unique_field_norm_ext (f := placeCompletionAbsoluteValue E w')
    (placeCompletionAbsoluteValue_extends E w') y).symm

attribute [local instance] FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal.fiberCompletionSemilocal_instAlgebraFiberCompletion
theorem spectralNorm_eq_absoluteValue_fiber
    [HasPrincipalDivisors K E] [HasPrincipalDivisors K F] [FiniteDimensional E F]
    (v : Place K E) (w' : v.fiber F) (y : w'.1.adicCompletion) :
    letI := placeCompletionRankOne v
    letI : NontriviallyNormedField v.adicCompletion :=
      Valued.toNontriviallyNormedField v.adicCompletion ℤᵐ⁰
    spectralNorm v.adicCompletion w'.1.adicCompletion y
      = placeCompletionAbsoluteValue E w'.1 y := by
  rcases w' with ⟨w', hw'⟩
  have hv : w'.restrict E = v := Place.mem_fiber.mp hw'
  subst hv
  exact spectralNorm_eq_absoluteValue (K := K) (E := E) w' y

theorem valuedAlgebraMap_le_one_iff (w' : Place K F) (g : F) :
    Valued.v (algebraMap F w'.adicCompletion g) ≤ 1 ↔ g ∈ w'.toValuationSubring := by
  have hval : Valued.v (algebraMap F w'.adicCompletion g) = w'.adicValuation g :=
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation'
      (v := w'.heightOneSpectrum) (K := F) g
  rw [hval]
  rcases eq_or_ne g 0 with rfl | hg
  · simp only [_root_.map_zero, zero_le_one, w'.toValuationSubring.zero_mem]
  · rw [w'.mem_iff_ord_nonneg hg, Place.ord, neg_nonneg]
    have hvne : w'.adicValuation g ≠ 0 := w'.adicValuation_ne_zero hg
    rw [show (0 : ℤ) = WithZero.log (1 : ℤᵐ⁰) from WithZero.log_one.symm]
    exact ⟨fun hle => WithZero.log_le_log hvne one_ne_zero |>.mpr hle,
      fun hlog => (WithZero.log_le_log hvne one_ne_zero).mp hlog⟩

theorem absoluteValue_algebraMap_le_one_iff
    (w' : Place K F) (g : F) :
    placeCompletionAbsoluteValue E w' (algebraMap F w'.adicCompletion g) ≤ 1
      ↔ g ∈ w'.toValuationSubring := by
  let := placeCompletionRankOne w'
  have hr : (0 : ℝ) < ((w'.ramificationIndex E : ℝ))⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (w'.ramificationIndex_pos (F := E)))

  show ‖algebraMap F w'.adicCompletion g‖ ^ ((w'.ramificationIndex E : ℝ))⁻¹ ≤ 1
    ↔ g ∈ w'.toValuationSubring
  constructor
  · intro hle
    have hn : ‖algebraMap F w'.adicCompletion g‖ ≤ 1 := by
      by_contra hgt
      have hgt' : 1 < ‖algebraMap F w'.adicCompletion g‖ := not_le.mp hgt
      exact absurd ((Real.one_lt_rpow_iff_of_pos (lt_trans one_pos hgt')).mpr
        (Or.inl ⟨hgt', hr⟩)) (not_lt.mpr hle)
    rw [Valued.toNormedField.norm_le_one_iff] at hn
    exact (valuedAlgebraMap_le_one_iff w' g).mp hn
  · intro hmem
    have hn : ‖algebraMap F w'.adicCompletion g‖ ≤ 1 := by
      rw [Valued.toNormedField.norm_le_one_iff]
      exact (valuedAlgebraMap_le_one_iff w' g).mpr hmem
    calc ‖algebraMap F w'.adicCompletion g‖ ^ ((w'.ramificationIndex E : ℝ))⁻¹
        ≤ 1 ^ ((w'.ramificationIndex E : ℝ))⁻¹ :=
          Real.rpow_le_rpow (norm_nonneg _) hn hr.le
      _ = 1 := Real.one_rpow _

attribute [local simp] FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal.completionSemilocalComponent_tmul
open FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal (completionSemilocalComponent completionSemilocalComponent_surjective completionSemilocalComponent_tmul)
theorem semilocalDistinctKernels_holds :
    SemilocalDistinctKernels K F E := by
  intro _ _ _ v w' w'' hne hker
  apply hne

  have hsurj' := completionSemilocalComponent_surjective v w'
  have hann : ∀ a ∈ RingHom.ker (completionSemilocalComponent F v w').toRingHom,
      completionSemilocalComponent F v w'' a = 0 := fun a ha => by
    have : a ∈ RingHom.ker (completionSemilocalComponent F v w'').toRingHom :=
      hker ▸ ha
    exact this
  let σ : w'.1.adicCompletion →ₐ[v.adicCompletion] w''.1.adicCompletion :=
    (Ideal.Quotient.liftₐ _ (completionSemilocalComponent F v w'') hann).comp
      (Ideal.quotientKerAlgEquivOfSurjective hsurj').symm.toAlgHom

  have hσcomp : ∀ x, σ (completionSemilocalComponent F v w' x)
      = completionSemilocalComponent F v w'' x := by
    intro x
    have hstep1 : (Ideal.quotientKerAlgEquivOfSurjective hsurj').symm
        (completionSemilocalComponent F v w' x) = Ideal.Quotient.mk _ x := by
      rw [show completionSemilocalComponent F v w' x
          = Ideal.quotientKerAlgEquivOfSurjective hsurj' (Ideal.Quotient.mk _ x) from rfl,
        AlgEquiv.symm_apply_apply]
    simp only [σ, AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.liftₐ_apply]
    erw [hstep1, Ideal.Quotient.lift_mk]
  have hσF : ∀ g : F, σ (algebraMap F w'.1.adicCompletion g)
      = algebraMap F w''.1.adicCompletion g := by
    intro g
    have h' := hσcomp ((1 : v.adicCompletion) ⊗ₜ[E] g)
    rwa [completionSemilocalComponent_tmul, map_one, one_mul,
      completionSemilocalComponent_tmul, map_one, one_mul] at h'

  let := placeCompletionRankOne v
  let : NontriviallyNormedField v.adicCompletion :=
    Valued.toNontriviallyNormedField v.adicCompletion ℤᵐ⁰
  have hσinj : Function.Injective σ := σ.toRingHom.injective
  have hσspec : ∀ y, spectralNorm v.adicCompletion w''.1.adicCompletion (σ y)
      = spectralNorm v.adicCompletion w'.1.adicCompletion y := by
    intro y
    unfold spectralNorm
    congr 1
    exact minpoly.algHom_eq σ hσinj y

  refine Subtype.ext ?_
  refine AlgebraicCurve.Place.ext (K := K) (F := F) (SetLike.ext fun g => ?_)

  rw [← absoluteValue_algebraMap_le_one_iff (K := K) (E := E) w'.1 g,
    ← absoluteValue_algebraMap_le_one_iff (K := K) (E := E) w''.1 g,
    ← spectralNorm_eq_absoluteValue_fiber (K := K) (E := E) v w'
      (algebraMap F w'.1.adicCompletion g),
    ← spectralNorm_eq_absoluteValue_fiber (K := K) (E := E) v w''
      (algebraMap F w''.1.adicCompletion g),
    ← hσF g, hσspec]

end DistinctKernels
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"

section FinrankCompletionRamificationInertia

p2m_open "IsLocalRing FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.IsLocalRing Valuation FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Valuation"

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]

theorem ramificationIdx_completion_eq
    (w' : Place K F) :
    (maximalIdeal (w'.restrict E).adicCompletionIntegers).ramificationIdx'
      (maximalIdeal w'.adicCompletionIntegers) = w'.ramificationIndex E := by
  set e := w'.ramificationIndex E with he
  have hepos : 0 < e := w'.ramificationIndex_pos (F := E)

  obtain ⟨π, hπval⟩ := IsDedekindDomain.HeightOneSpectrum.adicCompletion.exists_uniformizer E
    (w'.restrict E).heightOneSpectrum

  have hmap : (maximalIdeal (w'.restrict E).adicCompletionIntegers).map
      (algebraMap (w'.restrict E).adicCompletionIntegers w'.adicCompletionIntegers)
        = Ideal.span {algebraMap _ w'.adicCompletionIntegers π} := by
    rw [show maximalIdeal ((w'.restrict E).adicCompletionIntegers : Type _)
        = (w'.restrict E).heightOneSpectrum.completionIdeal E from rfl,
      IsDedekindDomain.HeightOneSpectrum.completionIdeal,
      IsDedekindDomain.HeightOneSpectrum.adicCompletion.maximalIdeal_eq_span_uniformizer E
        _ hπval,
      Ideal.map_span, Set.image_singleton]
  have hπval' : Valued.v (π : (w'.restrict E).adicCompletion)
      = (↑(Multiplicative.ofAdd (-1 : ℤ)) : ℤᵐ⁰) := hπval

  have hval : Valued.v ((algebraMap (w'.restrict E).adicCompletionIntegers
        w'.adicCompletionIntegers π : w'.adicCompletionIntegers) : w'.adicCompletion)
      = (↑(Multiplicative.ofAdd (-(e : ℤ))) : ℤᵐ⁰) := by
    rw [show ((algebraMap _ w'.adicCompletionIntegers π
          : w'.adicCompletionIntegers) : w'.adicCompletion)
        = placeCompletionComap E w' (π : (w'.restrict E).adicCompletion) from
      (placeCompletionIntegersComap_coe E w' π).symm,
      valued_adicCompletionComap, hπval', ← WithZero.coe_pow, WithZero.coe_inj,
      ← ofAdd_nsmul, nsmul_eq_mul, mul_neg_one, he]

  refine Ideal.ramificationIdx'_spec ?_ ?_
  · rw [hmap, Ideal.span_singleton_le_iff_mem,
      show maximalIdeal (w'.adicCompletionIntegers : Type _)
        = w'.heightOneSpectrum.completionIdeal F from rfl,
      IsDedekindDomain.HeightOneSpectrum.adicCompletion.mem_completionIdeal_pow, hval]
  · rw [hmap, Ideal.span_singleton_le_iff_mem,
      show maximalIdeal (w'.adicCompletionIntegers : Type _)
        = w'.heightOneSpectrum.completionIdeal F from rfl,
      IsDedekindDomain.HeightOneSpectrum.adicCompletion.mem_completionIdeal_pow, hval]
    simp only [WithZero.coe_le_coe, Multiplicative.ofAdd_le, not_le]
    omega

set_option maxHeartbeats 16000000 in

set_option synthInstance.maxHeartbeats 12800000 in
theorem integersToCompletion_commute
    (w' : Place K F) (a : (w'.restrict E).toValuationSubring) :
    algebraMap (w'.restrict E).adicCompletionIntegers w'.adicCompletionIntegers
        (algebraMap (w'.restrict E).toValuationSubring
          (w'.restrict E).adicCompletionIntegers a)
      = algebraMap w'.toValuationSubring w'.adicCompletionIntegers
          (restrictInclusion E w' a) := by
  apply Subtype.ext
  exact (placeCompletionComap_algebraMap_algebraMap E w' (a : E)).symm

set_option maxHeartbeats 16000000 in
set_option synthInstance.maxHeartbeats 8000000 in

theorem inertiaDeg_completion_eq
    (w' : Place K F) :
    (maximalIdeal (w'.restrict E).adicCompletionIntegers).inertiaDeg'
      (maximalIdeal w'.adicCompletionIntegers) = w'.inertiaDeg E := by

  have : IsLocalHom (algebraMap (w'.restrict E).adicCompletionIntegers
      w'.adicCompletionIntegers) :=
    isLocalHom_placeCompletionIntegersComap E w'
  have : (maximalIdeal w'.adicCompletionIntegers).LiesOver
      (maximalIdeal (w'.restrict E).adicCompletionIntegers) := by
    have hcomap : (maximalIdeal w'.adicCompletionIntegers).comap
        (algebraMap (w'.restrict E).adicCompletionIntegers w'.adicCompletionIntegers)
        = maximalIdeal (w'.restrict E).adicCompletionIntegers :=
      ((IsLocalRing.local_hom_TFAE (algebraMap (w'.restrict E).adicCompletionIntegers
        w'.adicCompletionIntegers)).out 1 5).mp ‹IsLocalHom _›
    exact ⟨hcomap.symm⟩
  rw [Ideal.inertiaDeg'_algebraMap]

  symm
  refine Algebra.finrank_eq_of_equiv_equiv
    (residueFieldEquivAdicCompletionResidue (w'.restrict E))
    (residueFieldEquivAdicCompletionResidue w') ?_

  ext a
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe]

  exact congrArg (IsLocalRing.residue w'.adicCompletionIntegers)
    (integersToCompletion_commute (K := K) (E := E) w' a)

attribute [local instance] FermatProofs.TateResidueTraceCompatibility.AlgebraicCurve.Place.instIsIntegrallyClosedAdicIntegers
attribute [local instance] FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSemilocal.fiberCompletionSemilocal_instAlgebraFiberCompletion
open FermatProofs.TateResidueTraceCompatibility.ModularCurve.FiberCompletionSeparable (isSeparable_fiberCompletion)
theorem finrankCompletionEqRamificationInertia_of_isSeparable [Algebra.IsSeparable E F] :
    FinrankCompletionEqRamificationInertia K F E := by
  intro _ _ _ v wfib
  have hv : wfib.1.restrict E = v := Place.mem_fiber.mp wfib.2

  have hsep : Algebra.IsSeparable v.adicCompletion wfib.1.adicCompletion :=
    isSeparable_fiberCompletion v wfib
  rcases wfib with ⟨w', hw'⟩
  dsimp only at hv hsep ⊢
  subst hv

  have : Algebra.IsSeparable (w'.restrict E).adicCompletion w'.adicCompletion := hsep
  have : Algebra.IsAlgebraic (w'.restrict E).adicCompletion w'.adicCompletion :=
    Algebra.IsAlgebraic.of_finite _ _
  have : IsIntegralClosure w'.adicCompletionIntegers
      (w'.restrict E).adicCompletionIntegers w'.adicCompletion :=
    isIntegralClosure_adicCompletionIntegers E w'
  have : IsNoetherian (w'.restrict E).adicCompletionIntegers w'.adicCompletionIntegers :=
    IsIntegralClosure.isNoetherian (w'.restrict E).adicCompletionIntegers
      (w'.restrict E).adicCompletion w'.adicCompletion w'.adicCompletionIntegers
  have : Module.Finite (w'.restrict E).adicCompletionIntegers w'.adicCompletionIntegers :=
    Module.IsNoetherian.finite _ _

  have hpne : maximalIdeal (w'.restrict E).adicCompletionIntegers ≠ ⊥ := by
    intro h
    exact IsDiscreteValuationRing.not_isField _
      ((IsLocalRing.isField_iff_maximalIdeal_eq).mpr h)

  have hef := Ideal.ramificationIdx_mul_inertiaDeg_of_isLocalRing
    w'.adicCompletionIntegers (w'.restrict E).adicCompletion w'.adicCompletion hpne
  rw [ramificationIdx_completion_eq (K := K) w',
    inertiaDeg_completion_eq (K := K) w'] at hef
  exact_mod_cast hef.symm

end FinrankCompletionRamificationInertia
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"

section Headline

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]

theorem completionTraceSum_of_isSeparable [Algebra.IsSeparable E F] :
    AlgebraicCurve.CompletionTraceSumFormula K F E :=
  completionTraceSumFormula_of_distinctKernels_finrank
    semilocalDistinctKernels_holds finrankCompletionEqRamificationInertia_of_isSeparable

end Headline
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"

end ModularCurve.FiberCompletionSeparable
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"
end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"

section
section

set_option maxHeartbeats 12800000
set_option synthInstance.maxHeartbeats 6400000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place KaehlerDifferential FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.KaehlerDifferential"
p2m_open "ModularCurve.ResidueTraceCompletion FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.ResidueTraceCompletion FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSeparable FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberLocalizedPolarApprox"
open ModularCurve.ResidueTheorem₂ ModularCurve.ResidueTheorem₃
p2m_open "ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve"

noncomputable section

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite Place.toValuationSubring HasCanonicalLocalResidueKStar.dataKStar Place.ord_prod"
p2m_open "AlgebraicCurve"

section Headline

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [HasCanonicalLocalResidueKStar K F]
variable {E : Type*} [Field E] [Algebra K E]
variable [HasCanonicalLocalResidueKStar K E]
variable [Algebra E F] [IsScalarTower K E F] [Algebra.IsIntegral E F]
variable [∀ w : Place K F, w.FiniteResidue] [FiniteDimensional E F]
variable [Nontrivial Ω[E⁄K]] [∀ v : Place K E, v.DCoordGenerates]
variable [Nontrivial Ω[F⁄K]] [∀ w : Place K F, w.DCoordGenerates]

open FermatProofs.S_AlgebraicCurve_tateAgreement.AlgebraicCurve (localResidueOnCompletion_algebraMap)
theorem fiberKaehlerCotraceResidueIdentity_of_traceCommute_traceSum
    (hyp270 : ResidueCommutesWithCompletionTrace K F E)
    (hCTS : CompletionTraceSumFormula K F E) :
    FiberKaehlerCotraceResidueIdentity K F E := by
  intro _ _ ωE _hωE _hωF v f
  calc ∑ w ∈ v.fiber F,
          kaehlerResidueTerm (kaehlerPullback K F E ωE) (diagonalHom K F f) w

      = ∑ w' ∈ (v.fiber F).attach,
          Algebra.trace K v.ResidueField
            (localResidueOnCompletion v
              (completionTraceAtPlace v w'.1 w'.2 f
                * algebraMap E v.adicCompletion (v.differentialCoeff ωE))) := by
        rw [← Finset.sum_attach (v.fiber F)
          (fun w => kaehlerResidueTerm (kaehlerPullback K F E ωE) (diagonalHom K F f) w)]
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [kaehlerResidueTerm_kaehlerPullback_diagonal_eq_dCoord_shift v w'.1 ωE f,
          hyp270 v w'.1 w'.2 (f * algebraMap E F (v.differentialCoeff ωE)),
          completionTraceAt_mul_algebraMap v w'.1 w'.2 f
            (v.differentialCoeff ωE)]

    _ = Algebra.trace K v.ResidueField
          (localResidueOnCompletion v
            ((∑ w' ∈ (v.fiber F).attach, completionTraceAtPlace v w'.1 w'.2 f)
              * algebraMap E v.adicCompletion (v.differentialCoeff ωE))) := by
        rw [Finset.sum_mul,
          localResidueOnCompletion_sum v (v.fiber F).attach _,
          map_sum]

    _ = Algebra.trace K v.ResidueField
          (localResidueOnCompletion v
            (algebraMap E v.adicCompletion (Algebra.trace E F f)
              * algebraMap E v.adicCompletion (v.differentialCoeff ωE))) := by
        rw [← hCTS v f]

    _ = Algebra.trace K v.ResidueField
          (v.localResidue (Algebra.trace E F f * v.differentialCoeff ωE)) := by
        rw [← map_mul, localResidueOnCompletion_algebraMap v]

    _ = kaehlerResidueTerm ωE (diagonalHom K E (Algebra.trace E F f)) v := by
        unfold kaehlerResidueTerm; rw [diagonalHom_apply]

end Headline
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"

section Compose

variable {K F : Type*} [Field K] [IsAlgClosed K] [DecidableEq (RatFunc K)]
variable [Field F] [Algebra K F] [HasCanonicalLocalResidueKStar K F]
variable [HasCanonicalDivisor (K := K) (F := F)] [∀ w : Place K F, w.DCoordGenerates]
variable [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
variable [Algebra.IsIntegral (RatFunc K) F] [Module.Finite (RatFunc K) F]
variable [HasLocalResidue K F]
variable [∀ w : Place K F, w.FiniteResidue]
variable [Nontrivial Ω[F⁄K]]

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (dX)
theorem residueTheoremK_of_traceCommute_of_pullback_ne_zero
    [HasPrincipalDivisors K F] [Algebra.IsSeparable (RatFunc K) F]
    [Nontrivial Ω[(RatFunc K)⁄K]] [∀ v : Place K (RatFunc K), v.DCoordGenerates]
    (hgen : kaehlerPullback K F (RatFunc K) (dX K) ≠ 0)
    (hyp270 : ResidueCommutesWithCompletionTrace K F (RatFunc K)) :
    ResidueTheoremK K F := by

  have hCTS : CompletionTraceSumFormula K F (RatFunc K) :=
    completionTraceSum_of_isSeparable (K := K) (F := F) (E := RatFunc K)

  exact residueTheoremK_of_fiberKaehlerCotraceResidueIdentity_ratFunc_isAlgClosed hgen
    (fiberKaehlerCotraceResidueIdentity_of_traceCommute_traceSum hyp270 hCTS)

theorem residueTheoremK_of_traceCommute_of_dCoordGenerates
    [HasPrincipalDivisors K F] [Algebra.IsSeparable (RatFunc K) F]
    [Nontrivial Ω[(RatFunc K)⁄K]] [∀ v : Place K (RatFunc K), v.DCoordGenerates]
    (hyp270 : ResidueCommutesWithCompletionTrace K F (RatFunc K)) :
    ResidueTheoremK K F :=
  residueTheoremK_of_traceCommute_of_pullback_ne_zero
    (kaehlerPullback_eq_kaehlerCotrace (K := K) (F := F) (E := RatFunc K) (dX K) ▸
      kaehlerCotrace_dX_ne_zero_of_isSeparable K F (RationalFunctionField.placeInfty K))
    hyp270

end Compose
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"

section S18AliasSR
namespace ModularCurve namespace TateResidueTheorem end TateResidueTheorem end ModularCurve
end S18AliasSR
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"

section
section

set_option maxHeartbeats 12800000
set_option synthInstance.maxHeartbeats 6400000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place LinearMap FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.LinearMap Submodule FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.Submodule"
p2m_open "ModularCurve.ResidueTraceCompletion FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.ResidueTraceCompletion ModularCurve.TateResidue FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.TateResidue FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.TateResidueTheorem"
open ModularCurve.FiberLocalizedPolarApprox

noncomputable section

namespace ModularCurve
namespace TateResidueTheorem
p2m_open "ModularCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"

section ResidueTheoremAlgClosed

variable {K F : Type*} [Field K] [IsAlgClosed K] [DecidableEq (RatFunc K)]
variable [Field F] [Algebra K F]
variable [HasCanonicalDivisor (K := K) (F := F)] [∀ w : Place K F, w.DCoordGenerates]
variable [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
variable [Algebra.IsIntegral (RatFunc K) F] [Module.Finite (RatFunc K) F]
variable [HasLocalResidue K F]
variable [∀ w : Place K F, w.FiniteResidue]
variable [Nontrivial Ω[F⁄K]]
variable [IsCurveOver K F] [IsCurveOver K (RatFunc K)]
variable [∀ u : Place K (RatFunc K), u.FiniteResidue]

theorem residueTheoremK_of_isAlgClosed₂
    [HasPrincipalDivisors K F] [Algebra.IsSeparable (RatFunc K) F]
    [Nontrivial Ω[(RatFunc K)⁄K]] [∀ v : Place K (RatFunc K), v.DCoordGenerates] :
    ResidueTheoremK K F :=
  residueTheoremK_of_traceCommute_of_dCoordGenerates
    (AlgebraicCurve.residueTraceCompletionCommute (E := RatFunc K))

end ResidueTheoremAlgClosed
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"

end ModularCurve.TateResidueTheorem
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.RationalFunctionField FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve FermatProofs.S_AlgebraicCurve_residueTheoremK_of_isAlgClosed.ModularCurve.FiberCompletionSemilocal"

theorem solution
    {K F : Type*} [Field K] [IsAlgClosed K] [DecidableEq (RatFunc K)]
    [Field F] [Algebra K F]
    [AlgebraicCurve.HasCanonicalDivisor (K := K) (F := F)]
    [∀ w : AlgebraicCurve.Place K F, w.DCoordGenerates]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [Algebra.IsIntegral (RatFunc K) F] [Module.Finite (RatFunc K) F]
    [AlgebraicCurve.HasLocalResidue K F]
    [∀ w : AlgebraicCurve.Place K F, w.FiniteResidue]
    [Nontrivial Ω[F⁄K]]
    [AlgebraicCurve.IsCurveOver K F] [AlgebraicCurve.IsCurveOver K (RatFunc K)]
    [∀ u : AlgebraicCurve.Place K (RatFunc K), u.FiniteResidue]
    [AlgebraicCurve.HasCanonicalLocalResidueKStar K F]
    [AlgebraicCurve.HasPrincipalDivisors K F] [Algebra.IsSeparable (RatFunc K) F]
    [Nontrivial Ω[(RatFunc K)⁄K]] [∀ v : AlgebraicCurve.Place K (RatFunc K), v.DCoordGenerates] :
    AlgebraicCurve.ResidueTheoremK K F :=
  ModularCurve.TateResidueTheorem.residueTheoremK_of_isAlgClosed₂

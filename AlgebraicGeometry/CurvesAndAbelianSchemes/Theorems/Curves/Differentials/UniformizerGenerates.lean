import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.FunctionFields.SeparatingTranscendental
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.CanonicalLocalResidue
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.AlgebraicCurves.ResidueTheoremRationalFunctions
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Differentials.CanonicalDivisor
section
namespace FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 6400000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open IsDedekindDomain
namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "IsCurveOver Place Place.FiniteResidue Place.FiniteResidue.finite IsCurveOver.exists_separating_transcendental"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring dCoord DCoordGenerates"
p2m_open "AlgebraicCurve.Place"

section Transport

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

private scoped instance instSMulCommClass_subring : SMulCommClass K v.toValuationSubring F :=
  IsScalarTower.to_smulCommClass

private theorem _root_.AlgebraicCurve.Place.kaehlerMap_subring_D_uniformizer :
    KaehlerDifferential.map K K v.toValuationSubring F
      (KaehlerDifferential.D K v.toValuationSubring v.uniformizerSubring) = v.dCoord := by
  rw [KaehlerDifferential.map_D K K v.toValuationSubring F]
  rfl

p2m_export "AlgebraicCurve.Place" "kaehlerMap_subring_D_uniformizer"
end Transport

end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

variable {K F}

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

open IsDedekindDomain Polynomial
namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place.FiniteResidue.finite"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring"
p2m_open "AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

variable {K F}

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

open IsDedekindDomain Polynomial IsLocalRing
open scoped TensorProduct

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place.FiniteResidue.finite"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring"
p2m_open "AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

variable {K F}

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

open IsDedekindDomain Polynomial IsLocalRing
namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place.FiniteResidue.finite"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring"
p2m_open "AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

variable {K F}

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

open IsDedekindDomain Polynomial IsLocalRing
namespace ValuationSubring
p2m_export "ValuationSubring" "comap mem_comap toSubring ext zero_mem mem_nonunits_iff mem_top toSubring_injective mul_mem mem_or_inv_mem add_mem eq_top_iff valuation inclusion"
p2m_open "ValuationSubring"

variable {F : Type*} [Field F]

end ValuationSubring
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place.FiniteResidue.finite"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring"
p2m_open "AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

variable {K F}

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

open IsLocalRing

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place.FiniteResidue.finite"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring"
p2m_open "AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

variable {K F}

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

open IsLocalRing

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place.FiniteResidue.finite"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring"
p2m_open "AlgebraicCurve.Place"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place.FiniteResidue.finite"
p2m_open "AlgebraicCurve"

section Gates

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace Place p2m_export "AlgebraicCurve.Place" "ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring" end Place
namespace Place
end Place
namespace Place
end Place
end Gates
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

p2m_open "IsLocalRing IntermediateField FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.IntermediateField IntermediateField.algebraAdjoinAdjoin"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place.FiniteResidue.finite"
p2m_open "AlgebraicCurve"

section AdjoinRingProperties

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem _root_.Transcendental.isPrincipalIdealRing_adjoin_of_transcendental {t : F} (ht : Transcendental K t) :
    IsPrincipalIdealRing ↥(Algebra.adjoin K ({t} : Set F)) :=
  _root_.Transcendental.isPrincipalIdealRing_adjoin ht

p2m_alias "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.Transcendental.isPrincipalIdealRing_adjoin_of_transcendental" "Transcendental.isPrincipalIdealRing_adjoin_of_transcendental"
private theorem _root_.Transcendental.isDedekindDomain_adjoin_of_transcendental {t : F} (ht : Transcendental K t) :
    IsDedekindDomain ↥(Algebra.adjoin K ({t} : Set F)) :=
  haveI := ht.isPrincipalIdealRing_adjoin_of_transcendental
  inferInstance

p2m_alias "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.Transcendental.isDedekindDomain_adjoin_of_transcendental" "Transcendental.isDedekindDomain_adjoin_of_transcendental"
private theorem _root_.Transcendental.isIntegrallyClosed_adjoin_of_transcendental {t : F} (ht : Transcendental K t) :
    IsIntegrallyClosed ↥(Algebra.adjoin K ({t} : Set F)) :=
  haveI := ht.isDedekindDomain_adjoin_of_transcendental
  inferInstance

p2m_alias "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.Transcendental.isIntegrallyClosed_adjoin_of_transcendental" "Transcendental.isIntegrallyClosed_adjoin_of_transcendental"
private theorem _root_.Transcendental.isNoetherianRing_adjoin_of_transcendental {t : F} (ht : Transcendental K t) :
    IsNoetherianRing ↥(Algebra.adjoin K ({t} : Set F)) :=
  haveI := ht.isPrincipalIdealRing_adjoin_of_transcendental
  inferInstance

p2m_alias "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.Transcendental.isNoetherianRing_adjoin_of_transcendental" "Transcendental.isNoetherianRing_adjoin_of_transcendental"
private theorem _root_.Algebra.FiniteType.finiteType_adjoin_singleton (t : F) :
    Algebra.FiniteType K ↥(Algebra.adjoin K ({t} : Set F)) :=
  Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton t)

p2m_alias "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.Algebra.FiniteType.finiteType_adjoin_singleton" "Algebra.FiniteType.finiteType_adjoin_singleton"
private theorem _root_.Transcendental.transcendental_inv₂ {t : F} (ht : Transcendental K t) :
    Transcendental K t⁻¹ := by
  rw [Transcendental, IsAlgebraic.inv_iff]; exact ht

p2m_alias "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.Transcendental.transcendental_inv₂" "Transcendental.transcendental_inv₂"
end AdjoinRingProperties
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

p2m_open "IntermediateField FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.IntermediateField"

namespace IntermediateField
p2m_export "IntermediateField" "toAlgebra val inclusion ext adjoin_simple_le_iff equivOfEq adjoin comap mem_top restrictScalars mem_bot mem_adjoin_simple_self smul_mem map"
p2m_open "IntermediateField"

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

end IntermediateField
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

p2m_open "IntermediateField FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.IntermediateField"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place.FiniteResidue.finite"
p2m_open "AlgebraicCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

noncomputable section

set_option linter.unusedSectionVars false

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place.FiniteResidue.finite"
p2m_open "AlgebraicCurve"

section SinglePlace₂

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace Place
end Place
end SinglePlace₂
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

section IsSeparableEngines

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

open FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve (Place.dCoordGenerates_of_valSubringKaehlerSpanTop valSubringKaehlerSpanTop_of_kaehlerFinite_of_isSeparable)
open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (ValSubringKaehlerFinite)
p2m_open_scoped "AlgebraicCurve.Place" in
theorem Place.dCoordGenerates_of_valSubringKaehlerFinite_of_isSeparable
    [∀ v : Place K F, Algebra.IsSeparable K (IsLocalRing.ResidueField v.toValuationSubring)]
    (hfin : ValSubringKaehlerFinite K F) (v : Place K F) :
    v.DCoordGenerates :=
  Place.dCoordGenerates_of_valSubringKaehlerSpanTop
    (valSubringKaehlerSpanTop_of_kaehlerFinite_of_isSeparable hfin) v

end IsSeparableEngines
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

section PerfectFieldEngines

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

open FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve (isSeparable_residueField_forall_of_perfectField)
open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (ValSubringKaehlerFinite)
p2m_open_scoped "AlgebraicCurve.Place" in
theorem Place.dCoordGenerates_of_valSubringKaehlerFinite_of_perfectField
    [PerfectField K] [∀ v : Place K F, v.FiniteResidue]
    (hfin : ValSubringKaehlerFinite K F) (v : Place K F) :
    v.DCoordGenerates :=
  haveI : ∀ v : Place K F,
      Algebra.IsSeparable K (IsLocalRing.ResidueField v.toValuationSubring) :=
    isSeparable_residueField_forall_of_perfectField
  Place.dCoordGenerates_of_valSubringKaehlerFinite_of_isSeparable hfin v

end PerfectFieldEngines
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

noncomputable section

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place.FiniteResidue.finite"
p2m_open "AlgebraicCurve"

section CoordinateChainWireRule

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

open FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve (ValSubringFiniteTypeModel valSubringKaehlerFinite_of_finiteTypeModel)
p2m_open_scoped "AlgebraicCurve.Place" in
theorem Place.dCoordGenerates_of_valSubringFiniteTypeModel_of_perfectField
    [PerfectField K] [∀ v : Place K F, v.FiniteResidue]
    (exists_model_of_holomorphic_constituent : ValSubringFiniteTypeModel K F) (v : Place K F) :
    v.DCoordGenerates :=
  Place.dCoordGenerates_of_valSubringKaehlerFinite_of_perfectField
    (valSubringKaehlerFinite_of_finiteTypeModel exists_model_of_holomorphic_constituent) v

open FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve (valSubringFiniteTypeModel_of_dedekindModel)
open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (ValSubringDedekindModel)
p2m_open_scoped "AlgebraicCurve.Place" in
theorem Place.dCoordGenerates_of_valSubringDedekindModel_of_perfectField
    [PerfectField K] [∀ v : Place K F, v.FiniteResidue]
    (exists_model_of_holomorphic_constituent : ValSubringDedekindModel K F) (v : Place K F) :
    v.DCoordGenerates :=
  Place.dCoordGenerates_of_valSubringFiniteTypeModel_of_perfectField
    (valSubringFiniteTypeModel_of_dedekindModel exists_model_of_holomorphic_constituent) v

open FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve (valSubringDedekindModel_of_hasSeparatingTranscendental)
open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (HasSeparatingTranscendental)
p2m_open_scoped "AlgebraicCurve.Place" in
theorem Place.dCoordGenerates_of_hasSeparatingTranscendental_of_perfectField
    [PerfectField K] [∀ v : Place K F, v.FiniteResidue]
    (hsep : HasSeparatingTranscendental K F) (v : Place K F) :
    v.DCoordGenerates :=
  Place.dCoordGenerates_of_valSubringDedekindModel_of_perfectField
    (valSubringDedekindModel_of_hasSeparatingTranscendental hsep) v

end CoordinateChainWireRule
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_dCoordGenerates_of_isCurveOver.AlgebraicCurve"

open FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver (AlgebraicCurve.hasSeparatingTranscendental_of_isCurveOver_of_perfectField)
theorem _root_.AlgebraicCurve.dCoordGenerates_of_isCurveOver {K F : Type*} [Field K] [Field F] [Algebra K F]
    [PerfectField K] [Algebra.EssFiniteType K F] [AlgebraicCurve.IsCurveOver K F] :
    ∀ v : AlgebraicCurve.Place K F, v.DCoordGenerates := by
  exact fun v => AlgebraicCurve.Place.dCoordGenerates_of_hasSeparatingTranscendental_of_perfectField
    (AlgebraicCurve.hasSeparatingTranscendental_of_isCurveOver_of_perfectField (K := K) (F := F)) v
end
end S_AlgebraicCurve_dCoordGenerates_of_isCurveOver
end FermatProofs
end
section

namespace AlgebraicCurve

end AlgebraicCurve
end

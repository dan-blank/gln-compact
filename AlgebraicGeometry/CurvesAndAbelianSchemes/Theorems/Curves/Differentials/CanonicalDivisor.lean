import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Algebraic.Defs
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.PlacesOverDVR
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.CanonicalDivisor
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.FunctionFields.SeparatingTranscendental
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.CanonicalLocalResidue
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.AlgebraicCurves.ResidueTheoremRationalFunctions
section
namespace FermatProofs.S_KaehlerDifferential_span_D_eq_top_of_transcendental

noncomputable section
p2m_open "Polynomial KaehlerDifferential FermatProofs.S_KaehlerDifferential_span_D_eq_top_of_transcendental.KaehlerDifferential"

namespace KaehlerDifferential
p2m_export "KaehlerDifferential" "tensorKaehlerEquivOfFormallyEtale polynomialEquiv tensorKaehlerEquivOfFormallyEtale_apply mapBaseChange_tmul D map_D map"
namespace FF2
p2m_open "KaehlerDifferential"

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {x : F} (hx : Transcendental K x)
  [Algebra.IsSeparable (IntermediateField.adjoin K ({x} : Set F)) F]

include hx in

private theorem exists_basis : ∃ b : Module.Basis Unit F Ω[F⁄K], b () = D K F x := by

  let e : RatFunc K ≃ₐ[K] IntermediateField.adjoin K ({x} : Set F) := RatFunc.algEquivOfTranscendental x hx
  let algKx : Algebra K[X] (IntermediateField.adjoin K ({x} : Set F)) := (e.toAlgHom.toRingHom.comp (algebraMap K[X] (RatFunc K))).toAlgebra
  let algF : Algebra K[X] F := ((algebraMap (IntermediateField.adjoin K ({x} : Set F)) F).comp (algebraMap K[X] (IntermediateField.adjoin K ({x} : Set F)))).toAlgebra
  have : IsScalarTower K[X] (IntermediateField.adjoin K ({x} : Set F)) F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower K K[X] (IntermediateField.adjoin K ({x} : Set F)) := IsScalarTower.of_algebraMap_eq (fun c => by
    change _ = (e.toAlgHom.toRingHom.comp (algebraMap K[X] (RatFunc K))) (C c)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.coe_toAlgHom]
    rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K K[X] (RatFunc K), AlgEquiv.commutes])
  have : IsScalarTower K K[X] F := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [IsScalarTower.algebraMap_apply K (IntermediateField.adjoin K ({x} : Set F)) F, IsScalarTower.algebraMap_apply K[X] (IntermediateField.adjoin K ({x} : Set F)) F,
      ← IsScalarTower.algebraMap_apply K K[X] (IntermediateField.adjoin K ({x} : Set F))])

  have : Algebra.FormallyEtale K[X] (RatFunc K) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors K[X])
  have : Algebra.FormallyEtale K[X] (IntermediateField.adjoin K ({x} : Set F)) :=
    Algebra.FormallyEtale.of_equiv (R := K[X]) (A := RatFunc K) { e with commutes' := fun _ => rfl }
  have : Algebra.FormallyEtale (IntermediateField.adjoin K ({x} : Set F)) F := Algebra.FormallyEtale.of_isSeparable (IntermediateField.adjoin K ({x} : Set F)) F
  have : Algebra.FormallyEtale K[X] F := Algebra.FormallyEtale.comp K[X] (IntermediateField.adjoin K ({x} : Set F)) F

  let b₀ : Module.Basis Unit K[X] Ω[K[X]⁄K] :=
    (Module.Basis.singleton Unit K[X]).map (polynomialEquiv K).symm
  have hb₀ : b₀ () = D K K[X] X := by simp [b₀]
  let ψ := tensorKaehlerEquivOfFormallyEtale K K[X] F
  refine ⟨(b₀.baseChange F).map ψ, ?_⟩
  have hX : algebraMap K[X] F X = x := by
    change algebraMap (IntermediateField.adjoin K ({x} : Set F)) F (e (algebraMap K[X] (RatFunc K) X)) = x
    rw [RatFunc.algebraMap_X]
    exact RatFunc.algEquivOfTranscendental_X x hx
  simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply, hb₀, ψ,
    tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, one_smul, map_D, hX]

end KaehlerDifferential.FF2

theorem _root_.KaehlerDifferential.span_D_eq_top_of_transcendental (K : Type*) [Field K] {F : Type*} [Field F] [Algebra K F] (x : F) (hx : Transcendental K x)
    [Algebra.IsSeparable (IntermediateField.adjoin K ({x} : Set F)) F] :
    Submodule.span F ({KaehlerDifferential.D K F x} : Set (KaehlerDifferential K F)) = ⊤ := by
  obtain ⟨b, hb⟩ := KaehlerDifferential.FF2.exists_basis hx
  have h := b.span_eq
  rwa [show Set.range b = {KaehlerDifferential.D K F x} by ext ω; simp [Set.range_unique, hb]] at h

end
end S_KaehlerDifferential_span_D_eq_top_of_transcendental
end FermatProofs
end
section
namespace FermatProofs.S_KaehlerDifferential_D_ne_zero_of_transcendental

noncomputable section
p2m_open "Polynomial KaehlerDifferential FermatProofs.S_KaehlerDifferential_D_ne_zero_of_transcendental.KaehlerDifferential"

namespace KaehlerDifferential
p2m_export "KaehlerDifferential" "tensorKaehlerEquivOfFormallyEtale polynomialEquiv tensorKaehlerEquivOfFormallyEtale_apply mapBaseChange_tmul D map_D map"
namespace FF2
p2m_open "KaehlerDifferential"

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {x : F} (hx : Transcendental K x)
  [Algebra.IsSeparable (IntermediateField.adjoin K ({x} : Set F)) F]

end KaehlerDifferential.FF2

open FermatProofs.S_KaehlerDifferential_span_D_eq_top_of_transcendental (KaehlerDifferential.FF2.exists_basis)
theorem _root_.KaehlerDifferential.D_ne_zero_of_transcendental (K : Type*) [Field K] {F : Type*} [Field F] [Algebra K F] (x : F) (hx : Transcendental K x)
    [Algebra.IsSeparable (IntermediateField.adjoin K ({x} : Set F)) F] :
    KaehlerDifferential.D K F x ≠ 0 := by
  obtain ⟨b, hb⟩ := KaehlerDifferential.FF2.exists_basis hx
  simpa [hb] using b.ne_zero ()

end
end S_KaehlerDifferential_D_ne_zero_of_transcendental
end FermatProofs
end
section
namespace FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 6400000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open IsDedekindDomain
namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "IsCurveOver Place Place.FiniteResidue HasPrincipalDivisors HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite HasCanonicalDivisor IsCurveOver.exists_separating_transcendental"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue ord ord_zero ord_one ord_mul ord_inv ord_coe_unit ord_coe_irreducible ord_unit_smul_zpow exists_unit_mul_zpow ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring dCoord DCoordGenerates dCoord_ne_zero differentialCoeff differentialCoeff_smul_dCoord differentialCoeff_unique ordDifferential ordDifferential_smul mem_maximalIdeal_iff_ord_pos"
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
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

def ValSubringKaehlerSpanTop : Prop :=
  ∀ v : Place K F,
    Submodule.span v.toValuationSubring
      {KaehlerDifferential.D K v.toValuationSubring (AlgebraicCurve.Place.uniformizerSubring v)} = ⊤

variable {K F}

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

open IsDedekindDomain Polynomial
namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "IsCurveOver Place Place.FiniteResidue HasPrincipalDivisors HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite HasCanonicalDivisor IsCurveOver.exists_separating_transcendental"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue ord ord_zero ord_one ord_mul ord_inv ord_coe_unit ord_coe_irreducible ord_unit_smul_zpow exists_unit_mul_zpow ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring dCoord DCoordGenerates dCoord_ne_zero differentialCoeff differentialCoeff_smul_dCoord differentialCoeff_unique ordDifferential ordDifferential_smul mem_maximalIdeal_iff_ord_pos"
p2m_open "AlgebraicCurve.Place"

section CotangentSpaceLemmas

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

@[reducible] noncomputable def _root_.AlgebraicCurve.Place.polynomialAlgebra : Algebra K[X] v.toValuationSubring :=
  (Polynomial.aeval (R := K) v.uniformizerSubring).toRingHom.toAlgebra

p2m_export "AlgebraicCurve.Place" "polynomialAlgebra"
theorem _root_.AlgebraicCurve.Place.polynomialAlgebra_algebraMap_X :
    letI := v.polynomialAlgebra
    algebraMap K[X] v.toValuationSubring X = v.uniformizerSubring :=
  aeval_X _

p2m_export "AlgebraicCurve.Place" "polynomialAlgebra_algebraMap_X"
@[reducible] def _root_.AlgebraicCurve.Place.polynomialIsScalarTower :
    letI := v.polynomialAlgebra
    IsScalarTower K K[X] v.toValuationSubring := by
  let := v.polynomialAlgebra
  refine IsScalarTower.of_algebraMap_eq fun a => ?_
  show _ = aeval v.uniformizerSubring (algebraMap K K[X] a)
  simp [Polynomial.algebraMap_eq, aeval_C]

p2m_export "AlgebraicCurve.Place" "polynomialIsScalarTower"
theorem _root_.AlgebraicCurve.Place.range_mapBaseChange_le_span_D_uniformizer :
    letI := v.polynomialAlgebra
    letI := v.polynomialIsScalarTower
    LinearMap.range (KaehlerDifferential.mapBaseChange K K[X] v.toValuationSubring)
      ≤ Submodule.span v.toValuationSubring
          {KaehlerDifferential.D K v.toValuationSubring v.uniformizerSubring} := by
  let := v.polynomialAlgebra
  let := v.polynomialIsScalarTower
  rintro _ ⟨t, rfl⟩
  induction t with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul b ω =>
    rw [KaehlerDifferential.mapBaseChange_tmul,
      show ω = (KaehlerDifferential.polynomialEquiv K ω) • (KaehlerDifferential.D K K[X] X) from
        ((KaehlerDifferential.polynomialEquiv K).symm_apply_apply ω).symm.trans
          (KaehlerDifferential.polynomialEquiv_symm K _),
      LinearMap.map_smul, KaehlerDifferential.map_D,
      show algebraMap K[X] v.toValuationSubring X = v.uniformizerSubring from aeval_X _,
      ← algebraMap_smul (A := v.toValuationSubring)]
    exact Submodule.smul_mem _ b
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

p2m_export "AlgebraicCurve.Place" "range_mapBaseChange_le_span_D_uniformizer"
theorem _root_.AlgebraicCurve.Place.range_mapBaseChange_eq_top_of_subsingleton
    (hsub :
      letI := v.polynomialAlgebra
      Subsingleton Ω[v.toValuationSubring⁄K[X]]) :
    letI := v.polynomialAlgebra
    letI := v.polynomialIsScalarTower
    LinearMap.range (KaehlerDifferential.mapBaseChange K K[X] v.toValuationSubring) = ⊤ := by
  let := v.polynomialAlgebra
  let := v.polynomialIsScalarTower
  rw [KaehlerDifferential.range_mapBaseChange]
  exact LinearMap.ker_eq_top.mpr (Subsingleton.elim _ _)

p2m_export "AlgebraicCurve.Place" "range_mapBaseChange_eq_top_of_subsingleton"
theorem _root_.AlgebraicCurve.Place.span_D_uniformizer_eq_top_of_subsingleton
    (hsub :
      letI := v.polynomialAlgebra
      Subsingleton Ω[v.toValuationSubring⁄K[X]]) :
    Submodule.span v.toValuationSubring
      {KaehlerDifferential.D K v.toValuationSubring v.uniformizerSubring} = ⊤ := by
  refine top_le_iff.mp ?_
  rw [← v.range_mapBaseChange_eq_top_of_subsingleton hsub]
  exact v.range_mapBaseChange_le_span_D_uniformizer

p2m_export "AlgebraicCurve.Place" "span_D_uniformizer_eq_top_of_subsingleton"
end CotangentSpaceLemmas
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

def ValSubringPolynomialFormallyUnramified : Prop :=
  ∀ v : Place K F,
    letI := v.polynomialAlgebra
    Subsingleton Ω[v.toValuationSubring⁄K[X]]

variable {K F}

theorem valSubringKaehlerSpanTop_of_polynomialFormallyUnramified
    (hfu : ValSubringPolynomialFormallyUnramified K F) :
    ValSubringKaehlerSpanTop K F :=
  fun v => v.span_D_uniformizer_eq_top_of_subsingleton (hfu v)

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

open IsDedekindDomain Polynomial IsLocalRing
open scoped TensorProduct

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "IsCurveOver Place Place.FiniteResidue HasPrincipalDivisors HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite HasCanonicalDivisor IsCurveOver.exists_separating_transcendental"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue ord ord_zero ord_one ord_mul ord_inv ord_coe_unit ord_coe_irreducible ord_unit_smul_zpow exists_unit_mul_zpow ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring dCoord DCoordGenerates dCoord_ne_zero differentialCoeff differentialCoeff_smul_dCoord differentialCoeff_unique ordDifferential ordDifferential_smul mem_maximalIdeal_iff_ord_pos"
p2m_open "AlgebraicCurve.Place"

section LocalResidueLemmas

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

theorem _root_.AlgebraicCurve.Place.maximalIdeal_eq_span_uniformizer :
    IsLocalRing.maximalIdeal v.toValuationSubring = Ideal.span {v.uniformizerSubring} :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp v.irreducible_uniformizerSubring

p2m_export "AlgebraicCurve.Place" "maximalIdeal_eq_span_uniformizer"
theorem _root_.AlgebraicCurve.Place.D_polynomialAlgebra_uniformizer :
    letI := v.polynomialAlgebra
    KaehlerDifferential.D K[X] v.toValuationSubring v.uniformizerSubring = 0 := by
  let := v.polynomialAlgebra
  rw [show v.uniformizerSubring = algebraMap K[X] v.toValuationSubring X from
    (v.polynomialAlgebra_algebraMap_X).symm]
  exact (KaehlerDifferential.D K[X] v.toValuationSubring).map_algebraMap X

p2m_export "AlgebraicCurve.Place" "D_polynomialAlgebra_uniformizer"
theorem _root_.AlgebraicCurve.Place.ker_algebraMap_residueField_eq_span :
    RingHom.ker (algebraMap v.toValuationSubring v.ResidueField)
      = Ideal.span {v.uniformizerSubring} := by
  rw [IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ker_residue,
    v.maximalIdeal_eq_span_uniformizer]

p2m_export "AlgebraicCurve.Place" "ker_algebraMap_residueField_eq_span"
theorem _root_.AlgebraicCurve.Place.formallyUnramified_polynomial_residueField_of_isSeparable
    [Algebra.IsSeparable K (IsLocalRing.ResidueField v.toValuationSubring)] :
    letI := v.polynomialAlgebra
    Algebra.FormallyUnramified K[X] (IsLocalRing.ResidueField v.toValuationSubring) := by
  let := v.polynomialAlgebra
  let := v.polynomialIsScalarTower
  have : Algebra.FormallyUnramified K (IsLocalRing.ResidueField v.toValuationSubring) :=
    Algebra.FormallyUnramified.of_isSeparable K _
  exact Algebra.FormallyUnramified.of_restrictScalars K K[X] _

p2m_export "AlgebraicCurve.Place" "formallyUnramified_polynomial_residueField_of_isSeparable"
theorem _root_.AlgebraicCurve.Place.subsingleton_residueKaehler_of_isSeparable
    [Algebra.IsSeparable K (IsLocalRing.ResidueField v.toValuationSubring)] :
    letI := v.polynomialAlgebra
    Subsingleton Ω[(IsLocalRing.ResidueField v.toValuationSubring)⁄K[X]] := by
  let := v.polynomialAlgebra
  have := v.formallyUnramified_polynomial_residueField_of_isSeparable
  exact Algebra.FormallyUnramified.subsingleton_kaehlerDifferential

p2m_export "AlgebraicCurve.Place" "subsingleton_residueKaehler_of_isSeparable"
theorem _root_.AlgebraicCurve.Place.subsingleton_residueTensor_polynomialKaehler_of_isSeparable
    [Algebra.IsSeparable K (IsLocalRing.ResidueField v.toValuationSubring)] :
    letI := v.polynomialAlgebra
    Subsingleton (v.ResidueField ⊗[v.toValuationSubring] Ω[v.toValuationSubring⁄K[X]]) := by
  let := v.polynomialAlgebra
  let := v.polynomialIsScalarTower
  have := v.subsingleton_residueKaehler_of_isSeparable
  refine subsingleton_of_forall_eq 0 fun t => ?_

  obtain ⟨c, rfl⟩ :=
    ((KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange K[X]
      v.toValuationSubring v.ResidueField
      Ideal.Quotient.mk_surjective) t).mp (Subsingleton.elim _ _)
  obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.toCotangent_surjective _ c
  simp only [KaehlerDifferential.kerCotangentToTensor_toCotangent]

  rw [v.ker_algebraMap_residueField_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with rfl
    rw [v.D_polynomialAlgebra_uniformizer, TensorProduct.tmul_zero]
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add, TensorProduct.tmul_add, hy, hz, add_zero]
  | smul a y hy IH =>

    have hres : (algebraMap v.toValuationSubring v.ResidueField y) = 0 := by
      rw [IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.residue_eq_zero_iff,
        v.maximalIdeal_eq_span_uniformizer]
      exact hy
    rw [smul_eq_mul, Derivation.leibniz, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, IH, smul_zero, zero_add,
      ← TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one, hres,
      TensorProduct.zero_tmul]

p2m_export "AlgebraicCurve.Place" "subsingleton_residueTensor_polynomialKaehler_of_isSeparable"
theorem _root_.AlgebraicCurve.Place.finite_polynomialKaehler_of_finite_kaehler
    [Module.Finite v.toValuationSubring Ω[v.toValuationSubring⁄K]] :
    letI := v.polynomialAlgebra
    Module.Finite v.toValuationSubring Ω[v.toValuationSubring⁄K[X]] := by
  let := v.polynomialAlgebra
  let := v.polynomialIsScalarTower
  exact Module.Finite.of_surjective
    (KaehlerDifferential.map K K[X] v.toValuationSubring v.toValuationSubring)
    (KaehlerDifferential.map_surjective K K[X] v.toValuationSubring)

p2m_export "AlgebraicCurve.Place" "finite_polynomialKaehler_of_finite_kaehler"
theorem _root_.AlgebraicCurve.Place.subsingleton_polynomialKaehler_of_isSeparable_of_finite
    [Algebra.IsSeparable K (IsLocalRing.ResidueField v.toValuationSubring)]
    [Module.Finite v.toValuationSubring Ω[v.toValuationSubring⁄K]] :
    letI := v.polynomialAlgebra
    Subsingleton Ω[v.toValuationSubring⁄K[X]] := by
  let := v.polynomialAlgebra
  have := v.finite_polynomialKaehler_of_finite_kaehler
  have := v.subsingleton_residueTensor_polynomialKaehler_of_isSeparable
  exact (IsLocalRing.subsingleton_tensorProduct (R := v.toValuationSubring)).mp ‹_›

p2m_export "AlgebraicCurve.Place" "subsingleton_polynomialKaehler_of_isSeparable_of_finite"
end LocalResidueLemmas
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

variable {K F}

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (ValSubringKaehlerFinite)
theorem valSubringPolynomialFormallyUnramified_of_kaehlerFinite_of_isSeparable
    [∀ v : Place K F, Algebra.IsSeparable K (IsLocalRing.ResidueField v.toValuationSubring)]
    (hfin : ValSubringKaehlerFinite K F) :
    ValSubringPolynomialFormallyUnramified K F := by
  intro v
  have := hfin v
  exact v.subsingleton_polynomialKaehler_of_isSeparable_of_finite

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

open IsDedekindDomain Polynomial IsLocalRing
namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "IsCurveOver Place Place.FiniteResidue HasPrincipalDivisors HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite HasCanonicalDivisor IsCurveOver.exists_separating_transcendental"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue ord ord_zero ord_one ord_mul ord_inv ord_coe_unit ord_coe_irreducible ord_unit_smul_zpow exists_unit_mul_zpow ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring dCoord DCoordGenerates dCoord_ne_zero differentialCoeff differentialCoeff_smul_dCoord differentialCoeff_unique ordDifferential ordDifferential_smul mem_maximalIdeal_iff_ord_pos"
p2m_open "AlgebraicCurve.Place"

section EssFiniteTypeLemmas

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

p2m_export "AlgebraicCurve.Place" "finite_kaehler_of_essFiniteType"
theorem _root_.AlgebraicCurve.Place.essFiniteType_of_exists_finiteType_isLocalization
    (h : ∃ (S₀ : Subalgebra K v.toValuationSubring) (M : Submonoid S₀),
      Algebra.FiniteType K S₀ ∧ IsLocalization M v.toValuationSubring) :
    Algebra.EssFiniteType K v.toValuationSubring :=
  (Algebra.essFiniteType_iff_exists_subalgebra K v.toValuationSubring).mpr
    (h.imp fun _ ⟨M, hft, hloc⟩ => ⟨M, hft, hloc⟩)

p2m_export "AlgebraicCurve.Place" "essFiniteType_of_exists_finiteType_isLocalization"
end EssFiniteTypeLemmas
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

def ValSubringFiniteTypeModel : Prop :=
  ∀ v : Place K F,
    ∃ (S₀ : Subalgebra K v.toValuationSubring) (M : Submonoid S₀),
      Algebra.FiniteType K S₀ ∧ IsLocalization M v.toValuationSubring

variable {K F}

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (ValSubringEssFiniteType)
theorem valSubringEssFiniteType_of_finiteTypeModel
    (exists_model_of_holomorphic_constituent : ValSubringFiniteTypeModel K F) :
    ValSubringEssFiniteType K F := fun v =>
  v.essFiniteType_of_exists_finiteType_isLocalization (exists_model_of_holomorphic_constituent v)

theorem valSubringEssFiniteType_iff_finiteTypeModel :
    ValSubringEssFiniteType K F ↔ ValSubringFiniteTypeModel K F := by
  constructor
  · intro heft v
    have := heft v
    exact (Algebra.essFiniteType_iff_exists_subalgebra K v.toValuationSubring).mp (heft v)
  · exact valSubringEssFiniteType_of_finiteTypeModel

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (ValSubringKaehlerFinite valSubringKaehlerFinite_of_essFiniteType)
theorem valSubringKaehlerFinite_of_finiteTypeModel
    (exists_model_of_holomorphic_constituent : ValSubringFiniteTypeModel K F) :
    ValSubringKaehlerFinite K F :=
  valSubringKaehlerFinite_of_essFiniteType
    (valSubringEssFiniteType_of_finiteTypeModel exists_model_of_holomorphic_constituent)

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

open IsDedekindDomain Polynomial IsLocalRing
namespace ValuationSubring
p2m_export "ValuationSubring" "comap idealOfLE mem_comap prime_idealOfLE toSubring ext zero_mem ofPrime_top mem_nonunits_iff ofPrime mem_or_inv_mem' mem_top toSubring_injective mul_mem mem_or_inv_mem add_mem eq_top_iff valuation inclusion ofPrime_idealOfLE ofPrime_bot"
p2m_open "ValuationSubring"

variable {F : Type*} [Field F]

end ValuationSubring
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "IsCurveOver Place Place.FiniteResidue HasPrincipalDivisors HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite HasCanonicalDivisor IsCurveOver.exists_separating_transcendental"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue ord ord_zero ord_one ord_mul ord_inv ord_coe_unit ord_coe_irreducible ord_unit_smul_zpow exists_unit_mul_zpow ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring dCoord DCoordGenerates dCoord_ne_zero differentialCoeff differentialCoeff_smul_dCoord differentialCoeff_unique ordDifferential ordDifferential_smul mem_maximalIdeal_iff_ord_pos"
p2m_open "AlgebraicCurve.Place"

section CenterIdeal

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

variable (A : Subalgebra K F) (hA : (A : Set F) ⊆ (v.toValuationSubring : Set F))

p2m_export "AlgebraicCurve.Place" "modelInclusion"
attribute [local simp] FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.Place.coe_modelInclusion

p2m_export "AlgebraicCurve.Place" "modelAlgebra"
p2m_export "AlgebraicCurve.Place" "centerIdeal"
attribute [local instance] FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.Place.centerIdeal_isPrime

p2m_export "AlgebraicCurve.Place" "isUnit_modelInclusion_of_not_mem_centerIdeal"
p2m_export "AlgebraicCurve.Place" "isUnit_modelInclusion_of_mem_primeCompl"
p2m_export "AlgebraicCurve.Place" "modelAlgebra_isScalarTower"
p2m_export "AlgebraicCurve.Place" "essFiniteType_of_finiteType_isLocalization_centerIdeal"
end CenterIdeal
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

variable {K F}

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (ValSubringDedekindModel valSubringEssFiniteType_of_dedekindModel)
theorem valSubringFiniteTypeModel_of_dedekindModel
    (exists_model_of_holomorphic_constituent : ValSubringDedekindModel K F) :
    ValSubringFiniteTypeModel K F :=
  valSubringEssFiniteType_iff_finiteTypeModel.mp
    (valSubringEssFiniteType_of_dedekindModel exists_model_of_holomorphic_constituent)

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

open IsLocalRing

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "IsCurveOver Place Place.FiniteResidue HasPrincipalDivisors HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite HasCanonicalDivisor IsCurveOver.exists_separating_transcendental"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue ord ord_zero ord_one ord_mul ord_inv ord_coe_unit ord_coe_irreducible ord_unit_smul_zpow exists_unit_mul_zpow ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring dCoord DCoordGenerates dCoord_ne_zero differentialCoeff differentialCoeff_smul_dCoord differentialCoeff_unique ordDifferential ordDifferential_smul mem_maximalIdeal_iff_ord_pos"
p2m_open "AlgebraicCurve.Place"

section CenterNonzero

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)
  (A : Subalgebra K F) (hA : (A : Set F) ⊆ (v.toValuationSubring : Set F))

p2m_export "AlgebraicCurve.Place" "centerIdeal_ne_bot_of_isFractionRing"
end CenterNonzero
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

section LocalizationSubalgebra

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)
  (A : Subalgebra K F) (hA : (A : Set F) ⊆ (v.toValuationSubring : Set F))

p2m_export "AlgebraicCurve.Place" "centerLocalizationSubalgebra"
attribute [local instance] FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.Place.centerLocalizationSubalgebra_isLocalization

attribute [local instance] FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.Place.centerLocalizationSubalgebra_isDomain

p2m_export "AlgebraicCurve.Place" "centerLocalizationSubalgebra_isDiscreteValuationRing"
attribute [local instance] FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.Place.centerLocalizationSubalgebra_isFractionRing

p2m_export "AlgebraicCurve.Place" "centerLocalizationSubalgebra_subset"
p2m_export "AlgebraicCurve.Place" "centerLocalizationValuationSubring"
attribute [local instance] FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.Place.centerLocalizationValuationSubring_isDiscreteValuationRing

p2m_export "AlgebraicCurve.Place" "centerLocalizationValuationSubring_le"
p2m_export "AlgebraicCurve.Place" "centerLocalizationValuationSubring_eq"
p2m_export "AlgebraicCurve.Place" "mem_centerLocalizationSubalgebra_of_mem"
p2m_export "AlgebraicCurve.Place" "isLocalization_centerIdeal_of_isDedekindDomain"
end LocalizationSubalgebra
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

variable {K F}

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

open IsLocalRing

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "IsCurveOver Place Place.FiniteResidue HasPrincipalDivisors HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite HasCanonicalDivisor IsCurveOver.exists_separating_transcendental"
p2m_open "AlgebraicCurve"

namespace Place
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue ord ord_zero ord_one ord_mul ord_inv ord_coe_unit ord_coe_irreducible ord_unit_smul_zpow exists_unit_mul_zpow ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring dCoord DCoordGenerates dCoord_ne_zero differentialCoeff differentialCoeff_smul_dCoord differentialCoeff_unique ordDifferential ordDifferential_smul mem_maximalIdeal_iff_ord_pos"
p2m_open "AlgebraicCurve.Place"

section IntegrallyClosed

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

p2m_export "AlgebraicCurve.Place" "isIntegrallyClosed_toValuationSubring"
p2m_export "AlgebraicCurve.Place" "mem_valuationSubring_of_isIntegral"
variable (B : Subalgebra K F) (hB : (B : Set F) ⊆ (v.toValuationSubring : Set F))

p2m_export "AlgebraicCurve.Place" "modelAlgebra_isScalarTower_top"
p2m_export "AlgebraicCurve.Place" "mem_valuationSubring_of_isIntegral_subalgebra"
p2m_export "AlgebraicCurve.Place" "integralClosure_subset_valuationSubring"
end IntegrallyClosed
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

section TwoCharts

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

variable {K F}

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (ValSubringDedekindModel ValSubringTwoAffineCharts valSubringDedekindFractionModel_of_twoAffineCharts valSubringDedekindModel_of_dedekindFractionModel)
theorem valSubringDedekindModel_of_twoAffineCharts
    (h : ValSubringTwoAffineCharts K F) :
    ValSubringDedekindModel K F :=
  valSubringDedekindModel_of_dedekindFractionModel
    (valSubringDedekindFractionModel_of_twoAffineCharts h)

end TwoCharts
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "IsCurveOver Place Place.FiniteResidue HasPrincipalDivisors HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite HasCanonicalDivisor IsCurveOver.exists_separating_transcendental"
p2m_open "AlgebraicCurve"

section Gates

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace Place p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue ord ord_zero ord_one ord_mul ord_inv ord_coe_unit ord_coe_irreducible ord_unit_smul_zpow exists_unit_mul_zpow ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring dCoord DCoordGenerates dCoord_ne_zero differentialCoeff differentialCoeff_smul_dCoord differentialCoeff_unique ordDifferential ordDifferential_smul mem_maximalIdeal_iff_ord_pos" end Place
namespace Place
end Place
p2m_export "AlgebraicCurve" "Place.toKSubalgebra"
namespace Place
end Place
p2m_export "AlgebraicCurve" "Place.coe_toKSubalgebra"
end Gates
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

p2m_open "IsLocalRing IntermediateField FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.IntermediateField IntermediateField.algebraAdjoinAdjoin"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "IsCurveOver Place Place.FiniteResidue HasPrincipalDivisors HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite HasCanonicalDivisor IsCurveOver.exists_separating_transcendental"
p2m_open "AlgebraicCurve"

section AdjoinRingProperties

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem _root_.Transcendental.isPrincipalIdealRing_adjoin_of_transcendental {t : F} (ht : Transcendental K t) :
    IsPrincipalIdealRing ↥(Algebra.adjoin K ({t} : Set F)) :=
  _root_.Transcendental.isPrincipalIdealRing_adjoin ht

p2m_alias "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.Transcendental.isPrincipalIdealRing_adjoin_of_transcendental" "Transcendental.isPrincipalIdealRing_adjoin_of_transcendental"
private theorem _root_.Transcendental.isDedekindDomain_adjoin_of_transcendental {t : F} (ht : Transcendental K t) :
    IsDedekindDomain ↥(Algebra.adjoin K ({t} : Set F)) :=
  haveI := ht.isPrincipalIdealRing_adjoin_of_transcendental
  inferInstance

p2m_alias "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.Transcendental.isDedekindDomain_adjoin_of_transcendental" "Transcendental.isDedekindDomain_adjoin_of_transcendental"
private theorem _root_.Transcendental.isIntegrallyClosed_adjoin_of_transcendental {t : F} (ht : Transcendental K t) :
    IsIntegrallyClosed ↥(Algebra.adjoin K ({t} : Set F)) :=
  haveI := ht.isDedekindDomain_adjoin_of_transcendental
  inferInstance

p2m_alias "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.Transcendental.isIntegrallyClosed_adjoin_of_transcendental" "Transcendental.isIntegrallyClosed_adjoin_of_transcendental"
private theorem _root_.Transcendental.isNoetherianRing_adjoin_of_transcendental {t : F} (ht : Transcendental K t) :
    IsNoetherianRing ↥(Algebra.adjoin K ({t} : Set F)) :=
  haveI := ht.isPrincipalIdealRing_adjoin_of_transcendental
  inferInstance

p2m_alias "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.Transcendental.isNoetherianRing_adjoin_of_transcendental" "Transcendental.isNoetherianRing_adjoin_of_transcendental"
private theorem _root_.Algebra.FiniteType.finiteType_adjoin_singleton (t : F) :
    Algebra.FiniteType K ↥(Algebra.adjoin K ({t} : Set F)) :=
  Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton t)

p2m_alias "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.Algebra.FiniteType.finiteType_adjoin_singleton" "Algebra.FiniteType.finiteType_adjoin_singleton"
private theorem _root_.Transcendental.transcendental_inv₂ {t : F} (ht : Transcendental K t) :
    Transcendental K t⁻¹ := by
  rw [Transcendental, IsAlgebraic.inv_iff]; exact ht

p2m_alias "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.Transcendental.transcendental_inv₂" "Transcendental.transcendental_inv₂"
end AdjoinRingProperties
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

section SeparatingTranscendental

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

variable {K F}

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (HasSeparatingTranscendental ValSubringDedekindModel valSubringTwoAffineCharts_of_hasSeparatingTranscendental)
theorem valSubringDedekindModel_of_hasSeparatingTranscendental
    (h : HasSeparatingTranscendental K F) :
    ValSubringDedekindModel K F :=
  valSubringDedekindModel_of_twoAffineCharts
    (valSubringTwoAffineCharts_of_hasSeparatingTranscendental h)

end SeparatingTranscendental
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

p2m_open "IntermediateField FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.IntermediateField"

namespace IntermediateField
p2m_export "IntermediateField" "toAlgebra inclusion_injective val inclusion ext adjoin_simple_le_iff equivOfEq smul_def adjoin comap mem_top restrictScalars mem_bot mem_adjoin_simple_self smul_mem map"
p2m_open "IntermediateField"

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

end IntermediateField
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

p2m_open "IntermediateField FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.IntermediateField"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "IsCurveOver Place Place.FiniteResidue HasPrincipalDivisors HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite HasCanonicalDivisor IsCurveOver.exists_separating_transcendental"
p2m_open "AlgebraicCurve"

section AbstractTorsionStructure

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

p2m_open_scoped "AlgebraicCurve.Place" in
theorem Place.dCoordGenerates_of_valSubringKaehlerSpanTop
    (hspan : ValSubringKaehlerSpanTop K F) (v : Place K F) :
    v.DCoordGenerates :=
  _root_.FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.Place.dCoordGenerates_of_valSubringKaehlerSpanTop hspan v

end AbstractTorsionStructure
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

noncomputable section

set_option linter.unusedSectionVars false

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "IsCurveOver Place Place.FiniteResidue HasPrincipalDivisors HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite HasCanonicalDivisor IsCurveOver.exists_separating_transcendental"
p2m_open "AlgebraicCurve"

section SinglePlace₂

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace Place
p2m_open_scoped "AlgebraicCurve.Place" in
theorem _root_.AlgebraicCurve.Place.isSeparable_residueField_of_perfectField_of_finiteResidue
    [PerfectField K] (v : Place K F) [v.FiniteResidue] :
    Algebra.IsSeparable K (IsLocalRing.ResidueField v.toValuationSubring) := by
  have : Module.Finite K (IsLocalRing.ResidueField v.toValuationSubring) :=
    Place.FiniteResidue.finite
  have : Algebra.IsAlgebraic K (IsLocalRing.ResidueField v.toValuationSubring) :=
    Algebra.IsAlgebraic.of_finite K _
  exact Algebra.IsAlgebraic.isSeparable_of_perfectField

end Place
p2m_export "AlgebraicCurve" "Place.isSeparable_residueField_of_perfectField_of_finiteResidue"
theorem isSeparable_residueField_forall_of_perfectField
    [PerfectField K] [∀ v : Place K F, v.FiniteResidue] :
    ∀ v : Place K F,
      Algebra.IsSeparable K (IsLocalRing.ResidueField v.toValuationSubring) :=
  fun v => v.isSeparable_residueField_of_perfectField_of_finiteResidue

end SinglePlace₂
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

section IsSeparableEngines

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (ValSubringKaehlerFinite)
theorem valSubringKaehlerSpanTop_of_kaehlerFinite_of_isSeparable
    [∀ v : Place K F, Algebra.IsSeparable K (IsLocalRing.ResidueField v.toValuationSubring)]
    (hfin : ValSubringKaehlerFinite K F) :
    ValSubringKaehlerSpanTop K F :=
  valSubringKaehlerSpanTop_of_polynomialFormallyUnramified
    (valSubringPolynomialFormallyUnramified_of_kaehlerFinite_of_isSeparable hfin)

end IsSeparableEngines
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

noncomputable section

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "IsCurveOver Place Place.FiniteResidue HasPrincipalDivisors HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite HasCanonicalDivisor IsCurveOver.exists_separating_transcendental"
p2m_open "AlgebraicCurve"

section CoordinateChainWireRule

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (HasSeparatingTranscendental)
open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.IntermediateField (finiteDimensional_adjoin_inv isSeparable_adjoin_inv)
open _root_.IntermediateField _root_.FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.IntermediateField in
theorem hasSeparatingTranscendental_of_isCurveOver_of_perfectField
    [PerfectField K] [Algebra.EssFiniteType K F] [IsCurveOver K F] :
    HasSeparatingTranscendental K F := by
  obtain ⟨t, htr, hfd, hsep⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  exact ⟨t, htr, hfd, hsep,
    finiteDimensional_adjoin_inv t,
    isSeparable_adjoin_inv t⟩

end CoordinateChainWireRule
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

noncomputable section

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "IsCurveOver Place Place.FiniteResidue HasPrincipalDivisors HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite HasCanonicalDivisor IsCurveOver.exists_separating_transcendental"
p2m_open "AlgebraicCurve"

section OrdWellDefined

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem valSubringKaehlerSpanTop_of_isCurveOver_of_perfectField
    [PerfectField K] [Algebra.EssFiniteType K F] [IsCurveOver K F] :
    ValSubringKaehlerSpanTop K F :=
  haveI : ∀ v : Place K F,
      Algebra.IsSeparable K (IsLocalRing.ResidueField v.toValuationSubring) :=
    isSeparable_residueField_forall_of_perfectField
  valSubringKaehlerSpanTop_of_kaehlerFinite_of_isSeparable
    (valSubringKaehlerFinite_of_finiteTypeModel
      (valSubringFiniteTypeModel_of_dedekindModel
        (valSubringDedekindModel_of_hasSeparatingTranscendental
          (hasSeparatingTranscendental_of_isCurveOver_of_perfectField (K := K) (F := F)))))

namespace Place
attribute [local simp] FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.Place.coe_modelInclusion
p2m_export "AlgebraicCurve.Place" "ext ResidueField FiniteResidue ord ord_zero ord_one ord_mul ord_inv ord_coe_unit ord_coe_irreducible ord_unit_smul_zpow exists_unit_mul_zpow ne_top' FiniteResidue.finite algebraMap_mem' toValuationSubring dCoord DCoordGenerates dCoord_ne_zero differentialCoeff differentialCoeff_smul_dCoord differentialCoeff_unique ordDifferential ordDifferential_smul mem_maximalIdeal_iff_ord_pos"
p2m_open "AlgebraicCurve.Place"

variable (v : Place K F)

theorem _root_.AlgebraicCurve.Place.ord_nonneg_of_mem₂ {f : F} (hf : f ∈ v.toValuationSubring) : 0 ≤ v.ord f :=
  _root_.AlgebraicCurve.Place.ord_nonneg_of_mem_placeCompletionAux v hf

p2m_export "AlgebraicCurve.Place" "ord_nonneg_of_mem₂"
theorem _root_.AlgebraicCurve.Place.mem_of_ord_nonneg₂ {f : F} (hf : f ≠ 0) (h : 0 ≤ v.ord f) :
    f ∈ v.toValuationSubring := _root_.AlgebraicCurve.Place.mem_of_ord_nonneg_localResidueAux v hf h

p2m_export "AlgebraicCurve.Place" "mem_of_ord_nonneg₂"
private theorem _root_.AlgebraicCurve.Place.ord_uniformizerSubring_eq_one : v.ord (AlgebraicCurve.Place.uniformizerSubring v : F) = 1 :=
  v.ord_coe_irreducible (IsDiscreteValuationRing.exists_irreducible v.toValuationSubring).choose_spec

p2m_export "AlgebraicCurve.Place" "ord_uniformizerSubring_eq_one"
private theorem _root_.AlgebraicCurve.Place.dCoord_eq_D_uniformizerSubring :
    v.dCoord = KaehlerDifferential.D K F (AlgebraicCurve.Place.uniformizerSubring v : F) := rfl

p2m_export "AlgebraicCurve.Place" "dCoord_eq_D_uniformizerSubring"

private theorem _root_.AlgebraicCurve.Place.exists_mem_D_eq_smul_dCoord (hspan : ValSubringKaehlerSpanTop K F)
    {x : F} (hx : x ∈ v.toValuationSubring) :
    ∃ c : F, c ∈ v.toValuationSubring ∧ KaehlerDifferential.D K F x = c • v.dCoord := by
  have hmem : KaehlerDifferential.D K v.toValuationSubring (⟨x, hx⟩ : v.toValuationSubring)
      ∈ Submodule.span v.toValuationSubring
          {KaehlerDifferential.D K v.toValuationSubring (AlgebraicCurve.Place.uniformizerSubring v)} := by
    rw [hspan v]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨(c : F), c.2, ?_⟩
  have h := congrArg (KaehlerDifferential.map K K v.toValuationSubring F) hc
  rw [LinearMap.map_smul_of_tower, v.kaehlerMap_subring_D_uniformizer, KaehlerDifferential.map_D] at h
  calc KaehlerDifferential.D K F x
      = KaehlerDifferential.D K F (algebraMap v.toValuationSubring F ⟨x, hx⟩) := rfl
    _ = c • v.dCoord := h.symm
    _ = (c : F) • v.dCoord := (algebraMap_smul F c v.dCoord).symm

p2m_export "AlgebraicCurve.Place" "exists_mem_D_eq_smul_dCoord"

private theorem _root_.AlgebraicCurve.Place.exists_unit_D_eq_smul_dCoord (hspan : ValSubringKaehlerSpanTop K F)
    [Nontrivial Ω[F⁄K]] [v.DCoordGenerates] {ϖ : F} (hϖ : v.ord ϖ = 1) :
    ∃ w : F, w ≠ 0 ∧ v.ord w = 0 ∧ KaehlerDifferential.D K F ϖ = w • v.dCoord := by
  have hϖ0 : ϖ ≠ 0 := fun h => by rw [h, v.ord_zero] at hϖ; exact zero_ne_one hϖ
  have hϖmem : ϖ ∈ v.toValuationSubring := v.mem_of_ord_nonneg₂ hϖ0 (by rw [hϖ]; exact zero_le_one)
  obtain ⟨c, hc, hDϖ⟩ := v.exists_mem_D_eq_smul_dCoord hspan hϖmem
  set π₀ : F := (AlgebraicCurve.Place.uniformizerSubring v : F) with hπ₀
  have hπ₀ord : v.ord π₀ = 1 := v.ord_uniformizerSubring_eq_one
  have hπ₀0 : π₀ ≠ 0 := fun h => by rw [h, v.ord_zero] at hπ₀ord; exact zero_ne_one hπ₀ord
  set a : F := π₀ / ϖ with ha
  have ha0 : a ≠ 0 := div_ne_zero hπ₀0 hϖ0
  have haord : v.ord a = 0 := by
    rw [ha, div_eq_mul_inv, v.ord_mul hπ₀0 (inv_ne_zero hϖ0), v.ord_inv, hπ₀ord, hϖ]; ring
  have hamem : a ∈ v.toValuationSubring := v.mem_of_ord_nonneg₂ ha0 haord.ge
  obtain ⟨d, hd, hDa⟩ := v.exists_mem_D_eq_smul_dCoord hspan hamem
  have hπ₀eq : π₀ = a * ϖ := by rw [ha, div_mul_cancel₀ _ hϖ0]
  have hD : v.dCoord = (a * c + ϖ * d) • v.dCoord := by
    conv_lhs => rw [v.dCoord_eq_D_uniformizerSubring, ← hπ₀, hπ₀eq, Derivation.leibniz, hDϖ, hDa]
    rw [smul_smul, smul_smul, ← add_smul, mul_comm ϖ d]
  have hone : a * c + ϖ * d = 1 := by
    have h1 : (1 - (a * c + ϖ * d)) • v.dCoord = 0 := by rw [sub_smul, one_smul, ← hD, sub_self]
    rcases smul_eq_zero.mp h1 with h | h
    · exact (sub_eq_zero.mp h).symm
    · exact absurd h v.dCoord_ne_zero

  have hacmem : a * c ∈ v.toValuationSubring := mul_mem hamem hc
  have hunit : IsUnit (⟨a * c, hacmem⟩ : v.toValuationSubring) := by
    by_contra hnu
    have hmax : (⟨a * c, hacmem⟩ : v.toValuationSubring) ∈ IsLocalRing.maximalIdeal v.toValuationSubring :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have hϖmax : (⟨ϖ, hϖmem⟩ : v.toValuationSubring) ∈ IsLocalRing.maximalIdeal v.toValuationSubring :=
      (v.mem_maximalIdeal_iff_ord_pos hϖ0 hϖmem).mpr (by rw [hϖ]; exact one_pos)
    have h1 : (1 : v.toValuationSubring) ∈ IsLocalRing.maximalIdeal v.toValuationSubring := by
      have : (1 : v.toValuationSubring)
          = ⟨a * c, hacmem⟩ + ⟨ϖ, hϖmem⟩ * ⟨d, hd⟩ := Subtype.ext (by
            show (1 : F) = a * c + ϖ * d
            exact hone.symm)
      rw [this]
      exact add_mem hmax (Ideal.mul_mem_right _ _ hϖmax)
    exact (IsLocalRing.maximalIdeal.isMaximal v.toValuationSubring).ne_top
      ((Ideal.eq_top_iff_one _).mpr h1)
  have hacord : v.ord (a * c) = 0 := by
    have := v.ord_coe_unit hunit.unit
    rwa [IsUnit.unit_spec] at this
  have hc0 : c ≠ 0 := by
    intro h0
    have hz : (⟨a * c, hacmem⟩ : v.toValuationSubring) = 0 := Subtype.ext (by simp [h0])
    rw [hz] at hunit
    exact not_isUnit_zero hunit
  have hcord : v.ord c = 0 := by
    rw [v.ord_mul ha0 hc0, haord, zero_add] at hacord
    exact hacord
  exact ⟨c, hc0, hcord, hDϖ⟩

p2m_export "AlgebraicCurve.Place" "exists_unit_D_eq_smul_dCoord"

private theorem _root_.AlgebraicCurve.Place.exists_ord_eq_zero_D_eq_smul_D (hspan : ValSubringKaehlerSpanTop K F)
    [Nontrivial Ω[F⁄K]] [v.DCoordGenerates]
    (π π' : F) (hπ : v.ord π = 1) (hπ' : v.ord π' = 1) :
    ∃ u : F, v.ord u = 0 ∧ KaehlerDifferential.D K F π' = u • KaehlerDifferential.D K F π := by
  obtain ⟨w, hw0, hw, hDπ⟩ := v.exists_unit_D_eq_smul_dCoord hspan hπ
  obtain ⟨w', hw0', hw', hDπ'⟩ := v.exists_unit_D_eq_smul_dCoord hspan hπ'
  refine ⟨w' / w, ?_, ?_⟩
  · rw [div_eq_mul_inv, v.ord_mul hw0' (inv_ne_zero hw0), v.ord_inv, hw', hw]; ring
  · rw [hDπ', hDπ, smul_smul, div_mul_cancel₀ _ hw0]

p2m_export "AlgebraicCurve.Place" "exists_ord_eq_zero_D_eq_smul_D"
end Place
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

theorem exists_ord_eq_zero_D_eq_smul_D_of_isCurveOver
    [PerfectField K] [Algebra.EssFiniteType K F] [IsCurveOver K F]
    (v : Place K F) (π π' : F) (hπ : v.ord π = 1) (hπ' : v.ord π' = 1) :
    ∃ u : F, v.ord u = 0 ∧ KaehlerDifferential.D K F π' = u • KaehlerDifferential.D K F π := by
  have hspan := valSubringKaehlerSpanTop_of_isCurveOver_of_perfectField (K := K) (F := F)
  have : v.DCoordGenerates := Place.dCoordGenerates_of_valSubringKaehlerSpanTop hspan v
  exact v.exists_ord_eq_zero_D_eq_smul_D hspan π π' hπ hπ'

theorem exists_mem_D_eq_smul_D_of_isCurveOver
    [PerfectField K] [Algebra.EssFiniteType K F] [IsCurveOver K F]
    (v : Place K F) {π : F} (hπ : v.ord π = 1) {x : F} (hx : x ∈ v.toValuationSubring) :
    ∃ c : F, c ∈ v.toValuationSubring ∧ KaehlerDifferential.D K F x = c • KaehlerDifferential.D K F π := by
  have hspan := valSubringKaehlerSpanTop_of_isCurveOver_of_perfectField (K := K) (F := F)
  have : v.DCoordGenerates := Place.dCoordGenerates_of_valSubringKaehlerSpanTop hspan v
  obtain ⟨c, hc, hDx⟩ := v.exists_mem_D_eq_smul_dCoord hspan hx
  obtain ⟨w, hw0, hw, hDπ⟩ := v.exists_unit_D_eq_smul_dCoord hspan hπ
  refine ⟨c / w, ?_, ?_⟩
  · rcases eq_or_ne c 0 with rfl | hc0
    · rw [zero_div]; exact zero_mem _
    · exact v.mem_of_ord_nonneg₂ (div_ne_zero hc0 hw0) (by
        rw [div_eq_mul_inv, v.ord_mul hc0 (inv_ne_zero hw0), v.ord_inv, hw, neg_zero, add_zero]
        exact v.ord_nonneg_of_mem₂ hc)
  · rw [hDx, hDπ, smul_smul, div_mul_cancel₀ _ hw0]

end OrdWellDefined
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

noncomputable section

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "IsCurveOver Place Place.FiniteResidue HasPrincipalDivisors HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite HasCanonicalDivisor IsCurveOver.exists_separating_transcendental"
p2m_open "AlgebraicCurve"

p2m_open "KaehlerDifferential IntermediateField FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.IntermediateField IntermediateField.algebraAdjoinAdjoin Polynomial"

section CanonicalDivisorExistence

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem hasCanonicalDivisor_of_generator_finiteSupport
    [IsCurveOver K F] [∀ v : Place K F, v.DCoordGenerates]
    {ω₀ : Ω[F⁄K]} (hω₀ : ω₀ ≠ 0) (hgen : Submodule.span F ({ω₀} : Set Ω[F⁄K]) = ⊤)
    (hfin : {v : Place K F | v.ordDifferential ω₀ ≠ 0}.Finite) :
    HasCanonicalDivisor (K := K) (F := F) := by
  classical
  refine ⟨fun ω hω => ?_⟩
  have hmem : ω ∈ Submodule.span F ({ω₀} : Set Ω[F⁄K]) := by rw [hgen]; exact Submodule.mem_top
  obtain ⟨g, rfl⟩ := Submodule.mem_span_singleton.mp hmem
  have hg : g ≠ 0 := by rintro rfl; exact hω (zero_smul _ _)
  obtain ⟨Dg, hDg, -⟩ := HasPrincipalDivisors.exists_divisor (K := K) g hg
  refine ⟨Dg + Finsupp.onFinset hfin.toFinset (fun v => v.ordDifferential ω₀)
      (fun v hv => hfin.mem_toFinset.mpr hv), fun v => ?_⟩
  rw [Finsupp.add_apply, Finsupp.onFinset_apply, hDg v]
  have hc : v.differentialCoeff ω₀ ≠ 0 := by
    intro h0; apply hω₀; rw [← v.differentialCoeff_smul_dCoord ω₀, h0, zero_smul]
  exact (v.ordDifferential_smul hg hc).symm

namespace Place
p2m_open_scoped "AlgebraicCurve.Place" in
private theorem _root_.AlgebraicCurve.Place.ordDifferential_D_eq_zero_of_span_eq_top (hspan : ValSubringKaehlerSpanTop K F)
    [Nontrivial Ω[F⁄K]] (v : Place K F) [v.DCoordGenerates]
    (s : v.toValuationSubring)
    (hs : Submodule.span v.toValuationSubring
      ({KaehlerDifferential.D K v.toValuationSubring s} : Set Ω[v.toValuationSubring⁄K]) = ⊤) :
    v.ordDifferential (KaehlerDifferential.D K F (s : F)) = 0 := by
  have h1mem : KaehlerDifferential.D K v.toValuationSubring s
      ∈ Submodule.span v.toValuationSubring
        ({KaehlerDifferential.D K v.toValuationSubring (AlgebraicCurve.Place.uniformizerSubring v)} : Set Ω[v.toValuationSubring⁄K]) := by
    rw [hspan v]; exact Submodule.mem_top
  have h2mem : KaehlerDifferential.D K v.toValuationSubring (AlgebraicCurve.Place.uniformizerSubring v)
      ∈ Submodule.span v.toValuationSubring
        ({KaehlerDifferential.D K v.toValuationSubring s} : Set Ω[v.toValuationSubring⁄K]) := by
    rw [hs]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1mem
  obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.mp h2mem
  have h1 : KaehlerDifferential.D K F (s : F) = (c : F) • v.dCoord := by
    have h := congrArg (KaehlerDifferential.map K K v.toValuationSubring F) hc
    rw [LinearMap.map_smul_of_tower, v.kaehlerMap_subring_D_uniformizer, KaehlerDifferential.map_D] at h
    calc KaehlerDifferential.D K F (s : F)
        = KaehlerDifferential.D K F (algebraMap v.toValuationSubring F s) := rfl
      _ = c • v.dCoord := h.symm
      _ = (c : F) • v.dCoord := (algebraMap_smul F c v.dCoord).symm
  have h2 : v.dCoord = (c' : F) • KaehlerDifferential.D K F (s : F) := by
    have h := congrArg (KaehlerDifferential.map K K v.toValuationSubring F) hc'
    rw [LinearMap.map_smul_of_tower, KaehlerDifferential.map_D, v.kaehlerMap_subring_D_uniformizer] at h
    calc v.dCoord = c' • KaehlerDifferential.D K F (algebraMap v.toValuationSubring F s) := h.symm
      _ = (c' : F) • KaehlerDifferential.D K F (s : F) := (algebraMap_smul F c' _).symm
  have hcc : (c' : F) * c = 1 := by
    have h3 : (1 - (c' : F) * c) • v.dCoord = 0 := by
      rw [sub_smul, one_smul, mul_smul, ← h1, ← h2, sub_self]
    rcases smul_eq_zero.mp h3 with h | h
    · exact (sub_eq_zero.mp h).symm
    · exact absurd h v.dCoord_ne_zero
  have hc0 : (c : F) ≠ 0 := fun h => by rw [h, mul_zero] at hcc; exact zero_ne_one hcc
  have hc'0 : (c' : F) ≠ 0 := fun h => by rw [h, zero_mul] at hcc; exact zero_ne_one hcc
  have hcord : v.ord (c : F) = 0 := by
    have hsum : v.ord (c' : F) + v.ord (c : F) = 0 := by rw [← v.ord_mul hc'0 hc0, hcc, v.ord_one]
    have h4 := v.ord_nonneg_of_mem₂ c.2
    have h5 := v.ord_nonneg_of_mem₂ c'.2
    omega
  have hcoeff : v.differentialCoeff (KaehlerDifferential.D K F (s : F)) = c :=
    v.differentialCoeff_unique h1
  show v.ord (v.differentialCoeff _) = 0
  rw [hcoeff]; exact hcord

end Place
p2m_export "AlgebraicCurve" "Place.ordDifferential_D_eq_zero_of_span_eq_top"

theorem mem_span_D_adjoin (t : F) (ω : Ω[↥(Algebra.adjoin K ({t} : Set F))⁄K]) :
    ω ∈ Submodule.span ↥(Algebra.adjoin K ({t} : Set F))
      ({KaehlerDifferential.D K ↥(Algebra.adjoin K ({t} : Set F))
        ⟨t, Algebra.self_mem_adjoin_singleton K t⟩} : Set Ω[↥(Algebra.adjoin K ({t} : Set F))⁄K]) := by
  have htop : ω ∈ Submodule.span ↥(Algebra.adjoin K ({t} : Set F))
      (Set.range (KaehlerDifferential.D K ↥(Algebra.adjoin K ({t} : Set F)))) := by
    rw [KaehlerDifferential.span_range_derivation]; exact Submodule.mem_top
  refine Submodule.span_le.mpr ?_ htop
  rintro _ ⟨r, rfl⟩
  have hr : (r : F) ∈ (Polynomial.aeval (R := K) t).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact r.2
  obtain ⟨Q, hQ⟩ := hr
  have hr' : r = Polynomial.aeval (⟨t, Algebra.self_mem_adjoin_singleton K t⟩ : Algebra.adjoin K ({t} : Set F)) Q := by
    apply Subtype.ext
    show (r : F) = (Algebra.adjoin K ({t} : Set F)).val (Polynomial.aeval _ Q)
    rw [← Polynomial.aeval_algHom_apply]
    exact hQ.symm
  rw [hr', Derivation.map_aeval]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

namespace Place
attribute [local instance] FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.Place.centerIdeal_isPrime
attribute [local simp] FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.Place.coe_modelInclusion
p2m_open_scoped "AlgebraicCurve.Place" in
private theorem _root_.AlgebraicCurve.Place.span_D_eq_top_of_isUnramifiedAt (v : Place K F) (T : Subalgebra K F)
    (hT : (T : Set F) ⊆ (v.toValuationSubring : Set F))
    {t : F} (hRT : Algebra.adjoin K ({t} : Set F) ≤ T)
    [IsDedekindDomain T] [IsFractionRing T F]
    (hunr : letI : Algebra ↥(Algebra.adjoin K ({t} : Set F)) T := (Subalgebra.inclusion hRT).toRingHom.toAlgebra
      Algebra.IsUnramifiedAt ↥(Algebra.adjoin K ({t} : Set F)) (v.centerIdeal T hT)) :
    Submodule.span v.toValuationSubring
      ({KaehlerDifferential.D K v.toValuationSubring
        ⟨t, hT (hRT (Algebra.self_mem_adjoin_singleton K t))⟩} : Set Ω[v.toValuationSubring⁄K]) = ⊤ := by
  let iRT : Algebra ↥(Algebra.adjoin K ({t} : Set F)) T := (Subalgebra.inclusion hRT).toRingHom.toAlgebra
  let iTO : Algebra T v.toValuationSubring := v.modelAlgebra T hT
  let iRO : Algebra ↥(Algebra.adjoin K ({t} : Set F)) v.toValuationSubring :=
    ((algebraMap T v.toValuationSubring).comp (algebraMap ↥(Algebra.adjoin K ({t} : Set F)) T)).toAlgebra
  have : IsScalarTower ↥(Algebra.adjoin K ({t} : Set F)) T v.toValuationSubring :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K ↥(Algebra.adjoin K ({t} : Set F)) v.toValuationSubring :=
    IsScalarTower.of_algebraMap_eq fun a => Subtype.ext rfl
  have hloc := v.isLocalization_centerIdeal_of_isDedekindDomain T hT
  have : Algebra.FormallyUnramified ↥(Algebra.adjoin K ({t} : Set F))
      (Localization.AtPrime (v.centerIdeal T hT)) := hunr
  let e : Localization.AtPrime (v.centerIdeal T hT) ≃ₐ[T] v.toValuationSubring :=
    IsLocalization.algEquiv (v.centerIdeal T hT).primeCompl _ _
  have : Algebra.FormallyUnramified ↥(Algebra.adjoin K ({t} : Set F)) v.toValuationSubring :=
    Algebra.FormallyUnramified.of_equiv (e.restrictScalars ↥(Algebra.adjoin K ({t} : Set F)))
  have hsub : Subsingleton Ω[v.toValuationSubring⁄↥(Algebra.adjoin K ({t} : Set F))] :=
    Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
  have hrange : LinearMap.range
      (KaehlerDifferential.mapBaseChange K ↥(Algebra.adjoin K ({t} : Set F)) v.toValuationSubring) = ⊤ := by
    rw [KaehlerDifferential.range_mapBaseChange]
    exact LinearMap.ker_eq_top.mpr (Subsingleton.elim _ _)
  have htO : algebraMap ↥(Algebra.adjoin K ({t} : Set F)) v.toValuationSubring
      ⟨t, Algebra.self_mem_adjoin_singleton K t⟩
        = ⟨t, hT (hRT (Algebra.self_mem_adjoin_singleton K t))⟩ := Subtype.ext rfl
  have hle : LinearMap.range
      (KaehlerDifferential.mapBaseChange K ↥(Algebra.adjoin K ({t} : Set F)) v.toValuationSubring)
      ≤ Submodule.span v.toValuationSubring
        ({KaehlerDifferential.D K v.toValuationSubring
          ⟨t, hT (hRT (Algebra.self_mem_adjoin_singleton K t))⟩} : Set Ω[v.toValuationSubring⁄K]) := by
    rintro _ ⟨x, rfl⟩
    induction x with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul b ω =>
      rw [KaehlerDifferential.mapBaseChange_tmul]
      refine Submodule.smul_mem _ b ?_
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (mem_span_D_adjoin t ω)
      rw [← hr, LinearMap.map_smul_of_tower, KaehlerDifferential.map_D, htO]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  exact top_le_iff.mp (hrange ▸ hle)

end Place
p2m_export "AlgebraicCurve" "Place.span_D_eq_top_of_isUnramifiedAt"

attribute [local instance] FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.Place.centerIdeal_isPrime
attribute [local instance] FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.Place.centerLocalizationValuationSubring_isDiscreteValuationRing
open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve.Place (div_mem_of_not_mem_centerIdeal)
open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.ValuationSubring (eq_of_isDiscreteValuationRing_of_le)
p2m_open_scoped "AlgebraicCurve.Place" in
theorem Place.eq_of_centerIdeal_eq (T : Subalgebra K F) [IsDedekindDomain T] [IsFractionRing T F]
    {v₁ v₂ : Place K F} (h₁ : (T : Set F) ⊆ (v₁.toValuationSubring : Set F))
    (h₂ : (T : Set F) ⊆ (v₂.toValuationSubring : Set F))
    (hP : v₁.centerIdeal T h₁ = v₂.centerIdeal T h₂) : v₁ = v₂ := by
  have hle : v₁.centerLocalizationValuationSubring T h₁ ≤ v₂.toValuationSubring := by
    intro x hx
    change x ∈ (v₁.centerLocalizationSubalgebra T h₁ : Subalgebra T F) at hx
    obtain ⟨a, s, hs, rfl⟩ := hx
    rw [← div_eq_mul_inv]
    exact div_mem_of_not_mem_centerIdeal v₂ T h₂ a (hP ▸ hs)
  have heq := eq_of_isDiscreteValuationRing_of_le hle v₂.ne_top'
  rw [v₁.centerLocalizationValuationSubring_eq T h₁] at heq
  cases v₁; cases v₂
  congr

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (transcendentalChart)
theorem adjoin_le_transcendentalChart (t : F) :
    Algebra.adjoin K ({t} : Set F) ≤ transcendentalChart K t := by
  intro x hx
  show x ∈ integralClosure ↥(Algebra.adjoin K ({t} : Set F)) F
  rw [mem_integralClosure_iff]
  exact isIntegral_algebraMap (R := ↥(Algebra.adjoin K ({t} : Set F))) (A := F) (x := ⟨x, hx⟩)

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

open FermatProofs.S_AlgebraicCurve_residueTheoremK_ratFunc_of_isAlgClosed.AlgebraicCurve (isAffineChart_transcendentalChart moduleFinite_integralClosure_adjoin transcendentalChart_subset_valuationSubring_of_mem)
theorem finite_ordDifferential_D_ne_zero (hspan : ValSubringKaehlerSpanTop K F)
    [IsCurveOver K F] [∀ v : Place K F, v.DCoordGenerates] [PerfectField K]
    {t : F} (htr : Transcendental K t) [FiniteDimensional K⟮t⟯ F] [Algebra.IsSeparable K⟮t⟯ F] :
    {v : Place K F | v.ordDifferential (KaehlerDifferential.D K F t) ≠ 0}.Finite := by
  classical
  have ht0 : t ≠ 0 := fun h => htr (h ▸ isAlgebraic_zero)
  have hRT : Algebra.adjoin K ({t} : Set F) ≤ transcendentalChart K t := adjoin_le_transcendentalChart t
  obtain ⟨hft, hded, hfrac⟩ := isAffineChart_transcendentalChart (K := K) htr
  have : IsDedekindDomain ↥(transcendentalChart K t) := hded
  have : IsFractionRing ↥(transcendentalChart K t) F := hfrac
  let iRT : Algebra ↥(Algebra.adjoin K ({t} : Set F)) ↥(transcendentalChart K t) :=
    (Subalgebra.inclusion hRT).toRingHom.toAlgebra
  have : IsScalarTower ↥(Algebra.adjoin K ({t} : Set F)) ↥(transcendentalChart K t) F :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsPrincipalIdealRing ↥(Algebra.adjoin K ({t} : Set F)) := htr.isPrincipalIdealRing_adjoin_of_transcendental
  have : IsDedekindDomain ↥(Algebra.adjoin K ({t} : Set F)) := htr.isDedekindDomain_adjoin_of_transcendental
  have hinj : Function.Injective (algebraMap ↥(Algebra.adjoin K ({t} : Set F)) ↥(transcendentalChart K t)) :=
    Subalgebra.inclusion_injective hRT
  have : FaithfulSMul ↥(Algebra.adjoin K ({t} : Set F)) ↥(transcendentalChart K t) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : Module.IsTorsionFree ↥(Algebra.adjoin K ({t} : Set F)) ↥(transcendentalChart K t) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro c x h
    rw [Algebra.smul_def] at h
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (hinj (by rw [h, map_zero]))
    · exact Or.inr h
  have : Module.Finite ↥(Algebra.adjoin K ({t} : Set F)) ↥(transcendentalChart K t) :=
    moduleFinite_integralClosure_adjoin (K := K) htr
  have : Algebra.EssFiniteType ↥(Algebra.adjoin K ({t} : Set F)) ↥(transcendentalChart K t) :=
    inferInstance
  have : FaithfulSMul ↥(Algebra.adjoin K ({t} : Set F)) (FractionRing ↥(transcendentalChart K t)) :=
    inferInstance
  have : Algebra.IsSeparable (FractionRing ↥(Algebra.adjoin K ({t} : Set F)))
      (FractionRing ↥(transcendentalChart K t)) := by
    let e₁ : FractionRing ↥(Algebra.adjoin K ({t} : Set F)) ≃ₐ[↥(Algebra.adjoin K ({t} : Set F))] K⟮t⟯ :=
      FractionRing.algEquiv _ K⟮t⟯
    let e₂ : FractionRing ↥(transcendentalChart K t) ≃ₐ[↥(transcendentalChart K t)] F :=
      FractionRing.algEquiv _ F
    refine Algebra.IsSeparable.of_equiv_equiv e₁.symm.toRingEquiv e₂.symm.toRingEquiv ?_
    ext r
    exact IsFractionRing.algEquiv_commutes e₁.symm e₂.symm r

  have hdiff : differentIdeal ↥(Algebra.adjoin K ({t} : Set F)) ↥(transcendentalChart K t) ≠ ⊥ :=
    differentIdeal_ne_bot
  have hfinP : {P : IsDedekindDomain.HeightOneSpectrum ↥(transcendentalChart K t) |
      P.asIdeal ∣ differentIdeal ↥(Algebra.adjoin K ({t} : Set F)) ↥(transcendentalChart K t)}.Finite :=
    Ideal.finite_factors hdiff

  obtain ⟨Dt, hDt, -⟩ := HasPrincipalDivisors.exists_divisor (K := K) t ht0
  have hpole : {v : Place K F | v.ord t < 0}.Finite := by
    refine (Dt.support.finite_toSet).subset ?_
    intro v hv
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finsupp.mem_support_iff] at hv ⊢
    rw [hDt v]; omega
  have hsub : ∀ v : Place K F, 0 ≤ v.ord t →
      ((transcendentalChart K t : Subalgebra K F) : Set F) ⊆ (v.toValuationSubring : Set F) := by
    intro v hv
    exact transcendentalChart_subset_valuationSubring_of_mem v (v.mem_of_ord_nonneg₂ ht0 hv)

  have key : ∀ (v : Place K F) (hv : 0 ≤ v.ord t),
      ¬ ((v.centerIdeal (transcendentalChart K t) (hsub v hv)) ∣
          differentIdeal ↥(Algebra.adjoin K ({t} : Set F)) ↥(transcendentalChart K t)) →
      v.ordDifferential (KaehlerDifferential.D K F t) = 0 := by
    intro v hv hndvd
    have hunr := (not_dvd_differentIdeal_iff (A := ↥(Algebra.adjoin K ({t} : Set F)))
      (B := ↥(transcendentalChart K t))).mp hndvd
    have hs := v.span_D_eq_top_of_isUnramifiedAt (transcendentalChart K t) (hsub v hv) hRT hunr
    exact v.ordDifferential_D_eq_zero_of_span_eq_top hspan
      ⟨t, (hsub v hv) (hRT (Algebra.self_mem_adjoin_singleton K t))⟩ hs

  have hS₂ : {v : Place K F | ∃ hv : 0 ≤ v.ord t, (v.centerIdeal (transcendentalChart K t) (hsub v hv)) ∣
      differentIdeal ↥(Algebra.adjoin K ({t} : Set F)) ↥(transcendentalChart K t)}.Finite := by
    have := hfinP.to_subtype
    let g : {v : Place K F | ∃ hv : 0 ≤ v.ord t, (v.centerIdeal (transcendentalChart K t) (hsub v hv)) ∣
        differentIdeal ↥(Algebra.adjoin K ({t} : Set F)) ↥(transcendentalChart K t)} →
        {P : IsDedekindDomain.HeightOneSpectrum ↥(transcendentalChart K t) |
          P.asIdeal ∣ differentIdeal ↥(Algebra.adjoin K ({t} : Set F)) ↥(transcendentalChart K t)} :=
      fun x => ⟨⟨x.1.centerIdeal (transcendentalChart K t) (hsub x.1 x.2.1), inferInstance,
        x.1.centerIdeal_ne_bot_of_isFractionRing (transcendentalChart K t) (hsub x.1 x.2.1)⟩, x.2.2⟩
    have hg : Function.Injective g := by
      rintro ⟨v₁, hv₁, hd₁⟩ ⟨v₂, hv₂, hd₂⟩ h
      have hP := congrArg (fun P => P.1.asIdeal) h
      exact Subtype.ext (Place.eq_of_centerIdeal_eq (transcendentalChart K t) _ _ hP)
    have := Finite.of_injective g hg
    exact Set.toFinite _
  refine (hpole.union hS₂).subset ?_
  intro v hv
  by_cases h0 : 0 ≤ v.ord t
  · right
    by_contra hnot
    exact hv (key v h0 (fun hd => hnot ⟨h0, hd⟩))
  · left
    exact lt_of_not_ge h0

theorem hasCanonicalDivisor_of_isCurveOver₂
    [PerfectField K] [Algebra.EssFiniteType K F] [IsCurveOver K F] :
    HasCanonicalDivisor (K := K) (F := F) := by
  have hspan := valSubringKaehlerSpanTop_of_isCurveOver_of_perfectField (K := K) (F := F)
  have : ∀ v : Place K F, v.DCoordGenerates := fun v =>
    Place.dCoordGenerates_of_valSubringKaehlerSpanTop hspan v
  obtain ⟨t, htr, hfd, hsep⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  have := hfd
  have := hsep
  exact hasCanonicalDivisor_of_generator_finiteSupport
    (KaehlerDifferential.D_ne_zero_of_transcendental K t htr)
    (KaehlerDifferential.span_D_eq_top_of_transcendental K t htr)
    (finite_ordDifferential_D_ne_zero hspan htr)

end CanonicalDivisorExistence
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

end AlgebraicCurve
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

end
p2m_reactivate "FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.Place FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve"

end
end S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver
end FermatProofs
end
section
attribute [-instance] AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom

open AlgebraicCurve
theorem AlgebraicCurve.hasCanonicalDivisor_of_isCurveOver
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    [PerfectField K] [Algebra.EssFiniteType K F] [AlgebraicCurve.IsCurveOver K F] :
    AlgebraicCurve.HasCanonicalDivisor (K := K) (F := F) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver.AlgebraicCurve.hasCanonicalDivisor_of_isCurveOver₂
end

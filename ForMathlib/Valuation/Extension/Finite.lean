import ForMathlib.Valuation.Extension.Basic
import ForMathlib.LinearAlgebra.Subspace.EchelonBasis
import ForMathlib.Curve.Extension.Integral
import ForMathlib.Curve.Reduction.Basic
import ForMathlib.Valuation.LocalAt
import ForMathlib.Valuation.Inertia.Basic
later_mathlib

open FunctionField IsLocalRing Module Polynomial

noncomputable section

namespace ValuationSubring

variable {F L : Type*} [Field F] [Field L] [Algebra F L] (O : ValuationSubring F)

variable {O} {U : ValuationSubring L} {x y : L}

theorem valuation_algebraMap_le_iff (hU : U.LiesOver O) {a b : F} :
    U.valuation (algebraMap F L a) ≤ U.valuation (algebraMap F L b) ↔
      O.valuation a ≤ O.valuation b := by
  obtain rfl : U.comap (algebraMap F L) = O := hU
  exact (U.isEquiv_valuation_comap (algebraMap F L) a b).symm

theorem valuation_algebraMap_lt_one_iff (hU : U.LiesOver O) {a : F} :
    U.valuation (algebraMap F L a) < 1 ↔ O.valuation a < 1 := by
  obtain rfl : U.comap (algebraMap F L) = O := hU
  exact (U.valuation_comap_lt_one_iff _).symm

theorem LiesOver.algebraMap_mem (hU : U.LiesOver O) (a : O) : algebraMap O L a ∈ U :=
  mem_comap.1 (Eq.ge hU a.2)

section IntegralClosure

variable (hU : U.LiesOver O)
include hU

theorem integralClosure_subset : (integralClosure O L : Set L) ⊆ U :=
  fun _ hx ↦ isIntegral_iff_forall_mem_valuationSubring.1 hx U
    hU.algebraMap_mem

def toResidueField : integralClosure O L →+* ResidueField U :=
  (residue U).comp ((algebraMap _ L).codRestrict U fun b ↦ integralClosure_subset hU b.2)

theorem mem_ker_toResidueField {b : integralClosure O L} :
    b ∈ RingHom.ker (toResidueField hU) ↔ U.valuation b < 1 :=
  (residue_eq_zero_iff _).trans (U.valuation_lt_one_iff _)

theorem isMaximal_ker_toResidueField : (RingHom.ker (toResidueField hU)).IsMaximal := by
  have := RingHom.ker_isPrime (toResidueField hU)
  have below : (RingHom.ker (toResidueField hU)).under O = maximalIdeal O := by
    ext a
    rw [O.valuation_lt_one_iff, ← valuation_algebraMap_lt_one_iff hU]
    exact mem_ker_toResidueField hU
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := O) _ (below ▸ inferInstance)

variable [Algebra.IsAlgebraic F L]

theorem mem_iff_exists_notMem_ker :
    x ∈ U ↔ ∃ b ∉ RingHom.ker (toResidueField hU), IsIntegral O (x * b) := by
  simp only [mem_ker_toResidueField, not_lt]
  constructor
  · intro hx
    obtain rfl : U.comap (algebraMap F L) = O := hU
    obtain ⟨b, unit, hb, hxb⟩ := U.exists_isIntegral_mul_of_isAlgebraic (K := F) hx
    exact ⟨⟨b, hb⟩, unit.ge, hxb⟩
  · rintro ⟨b, large, hxb⟩
    apply U.mem_of_valuation_le_one
    calc U.valuation x ≤ U.valuation (x * b) := by grw [map_mul, ← large, mul_one]
      _ ≤ 1 := U.valuation_le_one ⟨_, integralClosure_subset hU hxb⟩

theorem eq_of_ker_toResidueField_le {V : ValuationSubring L} (hV : V.LiesOver O)
    (le : RingHom.ker (toResidueField hU) ≤ RingHom.ker (toResidueField hV)) : U = V := by
  ext x
  rw [mem_iff_exists_notMem_ker hU, mem_iff_exists_notMem_ker hV,
    (isMaximal_ker_toResidueField hU).eq_of_le (RingHom.ker_ne_top _) le]

end IntegralClosure

end ValuationSubring

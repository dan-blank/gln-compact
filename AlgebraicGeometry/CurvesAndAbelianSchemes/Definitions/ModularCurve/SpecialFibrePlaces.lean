import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModularCurve.QAdicPlaceReduction
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModularCurve.ModuliSpecialization
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceEvaluation.Congruence
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceEvaluation.NonzeroOfOrderZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceEvaluation.Constants

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

namespace AlgebraicCurve.Place

open IsDedekindDomain WithZero IsLocalRing

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

end AlgebraicCurve.Place

noncomputable section

open AlgebraicCurve Polynomial

namespace ModularCurve

section Generators

variable (K : Type*) [Field K] (N : ℕ) [NeZero N]

def jGeomGen : modularFunctionFieldC K N := ⟨jExpansionOverField K, jExpansionOverField_mem K N⟩

def jNGeomGen : modularFunctionFieldC K N := ⟨jExpansionAtQPowOverField K N, jExpansionAtQPowOverField_mem K N⟩

@[simp] theorem coe_jGeomGen : ((jGeomGen K N : modularFunctionFieldC K N) : LaurentSeries K)
    = jExpansionOverField K := rfl

@[simp] theorem coe_jNGeomGen :
    ((jNGeomGen K N : modularFunctionFieldC K N) : LaurentSeries K) = jExpansionAtQPowOverField K N := rfl

theorem transcendental_jExpansionAtQPowOverField : Transcendental K (jExpansionAtQPowOverField K N) := by
  refine transcendental_iff.mpr fun p hp => ?_
  refine transcendental_iff.mp (transcendental_jExpansionOverField K) p ?_
  refine qExpand_injective N ?_
  rw [map_zero]
  calc qExpand K N (Polynomial.aeval (jExpansionOverField K) p)
      = qExpandAlgC K N (Polynomial.aeval (jExpansionOverField K) p) := rfl
    _ = Polynomial.aeval (qExpandAlgC K N (jExpansionOverField K)) p :=
        (Polynomial.aeval_algHom_apply _ _ _).symm
    _ = Polynomial.aeval (jExpansionAtQPowOverField K N) p := rfl
    _ = 0 := hp

theorem jGeomGen_sub_algebraMap_ne_zero (a : K) :
    jGeomGen K N - algebraMap K (modularFunctionFieldC K N) a ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  have hcoe : jExpansionOverField K = algebraMap K (LaurentSeries K) a := by
    have := congrArg (fun z : modularFunctionFieldC K N => (z : LaurentSeries K)) h
    simpa using this
  exact transcendental_jExpansionOverField K (hcoe ▸ isAlgebraic_algebraMap a)

theorem jNGeomGen_sub_algebraMap_ne_zero (a : K) :
    jNGeomGen K N - algebraMap K (modularFunctionFieldC K N) a ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  have hcoe : jExpansionAtQPowOverField K N = algebraMap K (LaurentSeries K) a := by
    have := congrArg (fun z : modularFunctionFieldC K N => (z : LaurentSeries K)) h
    simpa using this
  exact transcendental_jExpansionAtQPowOverField K N (hcoe ▸ isAlgebraic_algebraMap a)

end Generators

section Centre

variable (K : Type*) [Field K] (N : ℕ) [NeZero N]

def IsCentreOf (c : K × K) (w : Place K (modularFunctionFieldC K N)) : Prop :=
  0 < w.ord (jGeomGen K N - algebraMap K (modularFunctionFieldC K N) c.1) ∧
  0 < w.ord (jNGeomGen K N - algebraMap K (modularFunctionFieldC K N) c.2)

variable {K N}
variable {c : K × K} {w : Place K (modularFunctionFieldC K N)}

theorem IsCentreOf.jGeomGen_mem (h : IsCentreOf K N c w) :
    jGeomGen K N ∈ w.toValuationSubring := by
  have hmem : jGeomGen K N - algebraMap K (modularFunctionFieldC K N) c.1
      ∈ w.toValuationSubring :=
    w.mem_of_ord_nonneg (jGeomGen_sub_algebraMap_ne_zero K N c.1) h.1.le
  have := add_mem hmem (w.algebraMap_mem' c.1)
  rwa [sub_add_cancel] at this

theorem IsCentreOf.jNGeomGen_mem (h : IsCentreOf K N c w) :
    jNGeomGen K N ∈ w.toValuationSubring := by
  have hmem : jNGeomGen K N - algebraMap K (modularFunctionFieldC K N) c.2
      ∈ w.toValuationSubring :=
    w.mem_of_ord_nonneg (jNGeomGen_sub_algebraMap_ne_zero K N c.2) h.2.le
  have := add_mem hmem (w.algebraMap_mem' c.2)
  rwa [sub_add_cancel] at this

theorem IsCentreOf.evalAt_jGeomGen (h : IsCentreOf K N c w) :
    w.evalAt (jGeomGen K N) = c.1 := by
  have hcongr := w.evalAt_congr h.jGeomGen_mem
    (w.algebraMap_mem' c.1) (Or.inr h.1)
  rw [hcongr, w.evalAt_algebraMap]

theorem IsCentreOf.evalAt_jNGeomGen (h : IsCentreOf K N c w) :
    w.evalAt (jNGeomGen K N) = c.2 := by
  have hcongr := w.evalAt_congr h.jNGeomGen_mem
    (w.algebraMap_mem' c.2) (Or.inr h.2)
  rw [hcongr, w.evalAt_algebraMap]

theorem IsCentreOf.eq {c' : K × K} (h : IsCentreOf K N c w) (h' : IsCentreOf K N c' w) :
    c = c' := by
  have h1 : c.1 = c'.1 := by rw [← h.evalAt_jGeomGen, h'.evalAt_jGeomGen]
  have h2 : c.2 = c'.2 := by rw [← h.evalAt_jNGeomGen, h'.evalAt_jNGeomGen]
  exact Prod.ext h1 h2

theorem IsCentreOf.ne_of_ne {c' : K × K} {w' : Place K (modularFunctionFieldC K N)}
    (h : IsCentreOf K N c w) (h' : IsCentreOf K N c' w') (hcc : c ≠ c') : w ≠ w' := by
  rintro rfl
  exact hcc (h.eq h')

end Centre

end ModularCurve

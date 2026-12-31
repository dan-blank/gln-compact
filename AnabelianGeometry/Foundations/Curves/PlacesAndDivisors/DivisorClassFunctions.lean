import Mathlib
import AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.SameDivisor

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace DivisorClassFunctionCount

open PadicSections.B PadicSections.G.PrincipalDivisorValuation PadicSections.G.FunctionsWithSameDivisor PadicSections.G.PuncturedLineFrobeniusOrbits

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem deg_add (D D' : HDiv ka K) : (D + D').deg = D.deg + D'.deg := by
  unfold HDiv.deg
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

theorem deg_sub (D D' : HDiv ka K) : (D - D').deg = D.deg - D'.deg := by
  unfold HDiv.deg
  exact Finsupp.sum_sub_index (fun _ _ _ => by ring)

def dv (hb : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) (a : K) : HDiv ka K :=
  if h : a ≠ 0 then (hb.2.2.2.2.1 a h).choose else 0

variable (hb : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {S : Finset (HPlace ka K)} {n : ℕ} {E : Finset (HDiv ka K)}
  (hE : IsEffectiveDivisorSetOfDegree S n E) {D₀ : HDiv ka K} (hD₀ : ∀ V ∈ D₀.support, V ∉ S) (hdeg : D₀.deg = (n : ℤ))
include hb hE hD₀ hdeg

omit hb hE hD₀ hdeg in
theorem eq_of_near {V : HPlace ka K} {a b : K} {c : ka} (e : a = algebraMap ka K c * b)
    (ha : V.1.valuation (a - 1) < 1) (hb1 : V.1.valuation (b - 1) < 1) : a = b := by
  by_cases hc : c = 1
  · rw [e, hc, map_one, one_mul]
  exfalso
  have hc' : c - 1 ≠ 0 := sub_ne_zero.2 hc
  have h1 := const_val (K := K) hc' V
  have e2 : algebraMap ka K (c - 1) = (a - 1) - algebraMap ka K c * (b - 1) := by
    rw [e, map_sub, map_one]; ring
  have h3 : V.1.valuation (algebraMap ka K c * (b - 1)) < 1 := by
    rw [map_mul]
    by_cases hc0 : c = 0
    · rw [hc0, map_zero, map_zero, zero_mul]; exact zero_lt_one
    · rw [const_val hc0 V, one_mul]; exact hb1
  rw [e2] at h1
  have := lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ha h3)
  rw [h1] at this
  exact lt_irrefl _ this

end DivisorClassFunctionCount
end G
end PadicSections

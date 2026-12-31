import Mathlib
section
open Polynomial
noncomputable section
namespace DedekindConjecture
namespace deg1
section aff
variable {F : Type} [Field F]
def aff (P : F[X]) (a c : F) : F[X] := C (c ^ P.natDegree) * P.comp (C c⁻¹ * X + C (-(a * c⁻¹)))
theorem aff_natDegree (P : F[X]) (a : F) {c : F} (hc : c ≠ 0) : (aff P a c).natDegree = P.natDegree := by
  rw [aff, natDegree_C_mul (pow_ne_zero _ hc), natDegree_comp, natDegree_linear (inv_ne_zero hc), mul_one]
theorem aff_monic {P : F[X]} (hm : P.Monic) (a : F) {c : F} (hc : c ≠ 0) : (aff P a c).Monic := by
  have h1 : (C c⁻¹ * X + C (-(a * c⁻¹))).natDegree ≠ 0 := by
    rw [natDegree_linear (inv_ne_zero hc)]; exact one_ne_zero
  rw [Monic, aff, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp h1, hm.leadingCoeff,
    leadingCoeff_linear (inv_ne_zero hc), one_mul, ← mul_pow, mul_inv_cancel₀ hc, one_pow]
theorem aff_degree {P : F[X]} (hm : P.Monic) (a : F) {c : F} (hc : c ≠ 0) : (aff P a c).degree = P.degree := by
  rw [degree_eq_natDegree (aff_monic hm a hc).ne_zero, degree_eq_natDegree hm.ne_zero, aff_natDegree _ _ hc]
variable {K : Type} [Field K] [Algebra F K]
theorem aff_aeval (P : F[X]) (a : F) {c : F} (hc : c ≠ 0) {x : K} (hx : aeval x P = 0) :
    aeval (algebraMap F K a + algebraMap F K c * x) (aff P a c) = 0 := by
  have hc' : algebraMap F K c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have e : aeval (algebraMap F K a + algebraMap F K c * x) (C c⁻¹ * X + C (-(a * c⁻¹))) = x := by
    simp only [map_add, map_mul, aeval_C, aeval_X, map_neg, map_inv₀]
    field_simp
    ring
  rw [aff, map_mul, aeval_comp, e, hx, mul_zero]
theorem minpoly_aff {x : K} (hi : IsIntegral F x) (a : F) {c : F} (hc : c ≠ 0) :
    minpoly F (algebraMap F K a + algebraMap F K c * x) = aff (minpoly F x) a c := by
  have hc' : algebraMap F K c ≠ 0 := (_root_.map_ne_zero _).2 hc
  refine (minpoly.unique _ _ (aff_monic (minpoly.monic hi) a hc) (aff_aeval _ a hc (minpoly.aeval F x)) fun q hq h => ?_).symm
  rw [aff_degree (minpoly.monic hi) a hc]
  have h1 := aff_aeval q (-(a * c⁻¹)) (inv_ne_zero hc) h
  have e : algebraMap F K (-(a * c⁻¹)) + algebraMap F K c⁻¹ * (algebraMap F K a + algebraMap F K c * x) = x := by
    simp only [map_neg, map_mul, map_inv₀]
    field_simp
    ring
  rw [e] at h1
  have h2 := minpoly.min F x (aff_monic hq _ (inv_ne_zero hc)) h1
  rwa [aff_degree hq _ (inv_ne_zero hc)] at h2
end aff
section roots
variable {E : Type} [Field E]
theorem aff_prod (s : Multiset E) (a : E) {c : E} (hc : c ≠ 0) :
    aff (s.map fun z => X - C z).prod a c = (s.map fun z => X - C (a + c * z)).prod := by
  have hu : (C c : E[X]) * C c⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hc, C_1]
  rw [aff, natDegree_multiset_prod_X_sub_C_eq_card]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_comp, sub_comp, X_comp, C_comp]
    rw [← ih, pow_succ, C_mul]
    simp only [map_neg, map_mul, map_add, add_comp]
    linear_combination (C (c ^ s.card) * (((s.map fun z => X - C z).prod.comp (C c⁻¹ * X + -(C a * C c⁻¹))) * (X - C a))) * hu
theorem aff_map {F : Type} [Field F] (σ : F →+* E) (P : F[X]) (a c : F) :
    (aff P a c).map σ = aff (P.map σ) (σ a) (σ c) := by
  simp [aff, Polynomial.map_comp, natDegree_map]
theorem aff_splits {F : Type} [Field F] (σ : F →+* E) {P : F[X]} (hm : P.Monic) (hs : (P.map σ).Splits) (a : F) {c : F}
    (hc : c ≠ 0) : (aff P a c).map σ = ((P.map σ).roots.map fun z => X - C (σ a + σ c * z)).prod := by
  rw [aff_map, ← aff_prod _ _ ((_root_.map_ne_zero σ).2 hc), ← hs.eq_prod_roots_of_monic (hm.map σ)]
end roots
end deg1
end DedekindConjecture
end
end
section
open Complex Set MeasureTheory Filter Topology Asymptotics
noncomputable section
namespace DedekindConjecture
namespace fin

def gR (t : ℝ) : ℝ := if 1 < t then Int.fract t else 0
def g (t : ℝ) : ℂ := (gR t : ℂ)

def M (s : ℂ) : ℂ := mellin g (-s)

end fin
end DedekindConjecture
end
end

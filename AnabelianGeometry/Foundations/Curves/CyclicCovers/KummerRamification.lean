import Mathlib
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerLocalStatements
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamificationStatements
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer
import AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.Main

namespace PadicSections
namespace G
open B

theorem exists_eq_sum_range_algebraMap_mul_pow {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} (hn : 1 ≤ n)
    {f : F} {y : E} (hy : y ^ n = algebraMap F E f)
    (hg : IntermediateField.adjoin F ({y} : Set E) = ⊤) (x : E) :
    ∃ g : ℕ → F, x = ∑ i ∈ Finset.range n, algebraMap F E (g i) * y ^ i := by
  classical
  have hn0 : n ≠ 0 := by omega
  set q : Polynomial F := Polynomial.X ^ n - Polynomial.C f with hq
  have hqm : q.Monic := Polynomial.monic_X_pow_sub_C f hn0
  have hqd : q.natDegree = n := Polynomial.natDegree_X_pow_sub_C
  have hq1 : q ≠ 1 := by intro h; rw [h, Polynomial.natDegree_one] at hqd; omega
  have hqy : Polynomial.aeval y q = 0 := by simp [hq, hy]
  have hint : IsIntegral F y := ⟨q, hqm, by rw [← Polynomial.aeval_def]; exact hqy⟩
  have hx : x ∈ Algebra.adjoin F ({y} : Set E) := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hg]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, hp⟩ := hx
  rw [← hp]
  refine ⟨fun i => (p %ₘ q).coeff i, ?_⟩
  change Polynomial.aeval y p = _
  have hlt : (p %ₘ q).natDegree < n := hqd ▸ Polynomial.natDegree_modByMonic_lt p hqm hq1
  conv_lhs => rw [← Polynomial.modByMonic_add_div p q]
  rw [map_add, map_mul, hqy, zero_mul, add_zero, Polynomial.aeval_eq_sum_range' hlt]
  simp [Algebra.smul_def]

theorem eq_of_zpow_eq_of_lt_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h0 : a ≠ 0)
    (h1 : a < 1) {m m' : ℤ} (h : a ^ m = a ^ m') : m = m' :=
  (zpow_right_strictAnti₀ (zero_lt_iff.2 h0) h1).injective h

theorem pos_of_zpow_lt_one_of_lt_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h0 : a ≠ 0)
    (h1 : a < 1) {m : ℤ} (h : a ^ m < 1) : 0 < m := by
  have := (zpow_right_strictAnti₀ (zero_lt_iff.2 h0) h1).lt_iff_gt (a := m) (b := 0)
  rw [zpow_zero] at this
  exact this.1 h


theorem valuation_algebraMap_eq_valuation_algebraMap_zpow {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E]
    [Algebra F E] [Algebra k E] (V : HPlace k F) (W : HPlace k E) (hW : FunctionFieldPlaceLiesOver W V) {t : F}
    (ht : IsUnif V t) {g : F} {m : ℤ} (hg : V.1.valuation g = V.1.valuation t ^ m) :
    W.1.valuation (algebraMap F E g) = W.1.valuation (algebraMap F E t) ^ m := by
  have hmem : ∀ a : F, algebraMap F E a ∈ W.1 ↔ a ∈ V.1 := fun a => by
    unfold FunctionFieldPlaceLiesOver at hW
    rw [← hW, ValuationSubring.mem_comap]
  have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero V ht (by rw [h, Valuation.map_zero])
  have htm : t ^ m ≠ 0 := zpow_ne_zero _ ht0
  set a := g * (t ^ m)⁻¹ with ha
  have hva : V.1.valuation a = 1 := by
    rw [ha, map_mul, map_inv₀, map_zpow₀, hg,
      mul_inv_cancel₀ (zpow_ne_zero _ ((Valuation.ne_zero_iff _).2 ht0))]
  have ha0 : a ≠ 0 := fun h => by rw [h, Valuation.map_zero] at hva; exact zero_ne_one hva
  have h1 : W.1.valuation (algebraMap F E a) ≤ 1 :=
    (W.1.valuation_le_one_iff _).2 ((hmem a).2 ((V.1.valuation_le_one_iff _).1 hva.le))
  have h2 : W.1.valuation (algebraMap F E a⁻¹) ≤ 1 := by
    refine (W.1.valuation_le_one_iff _).2 ((hmem _).2 ((V.1.valuation_le_one_iff _).1 ?_))
    rw [map_inv₀, hva, inv_one]
  have h3 : W.1.valuation (algebraMap F E a) * W.1.valuation (algebraMap F E a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha0, map_one, map_one]
  have h4 : W.1.valuation (algebraMap F E a) = 1 := by
    refine le_antisymm h1 ?_
    calc (1 : _) = _ := h3.symm
      _ ≤ _ := mul_le_of_le_one_right' h2
  have hg' : g = a * t ^ m := by rw [ha, mul_assoc, inv_mul_cancel₀ htm, mul_one]
  rw [hg', map_mul, map_mul, h4, one_mul, map_zpow₀, map_zpow₀ (W.1.valuation)]

theorem valuation_algebraMap_uniformizer_lt_one {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E]
    [Algebra F E] [Algebra k E] (V : HPlace k F) (W : HPlace k E) (hW : FunctionFieldPlaceLiesOver W V) {t : F}
    (ht : IsUnif V t) : W.1.valuation (algebraMap F E t) < 1 := by
  have hmem : ∀ a : F, algebraMap F E a ∈ W.1 ↔ a ∈ V.1 := fun a => by
    unfold FunctionFieldPlaceLiesOver at hW
    rw [← hW, ValuationSubring.mem_comap]
  have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero V ht (by rw [h, Valuation.map_zero])
  have hv : 1 < V.1.valuation t⁻¹ := by
    rw [map_inv₀]
    exact (one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht0))).2 ht.1
  have hn : t⁻¹ ∉ V.1 := fun h => absurd ((V.1.valuation_le_one_iff _).2 h) (not_le.2 hv)
  have hw : 1 < W.1.valuation (algebraMap F E t⁻¹) := by
    by_contra h
    exact hn ((hmem _).1 ((W.1.valuation_le_one_iff _).1 (not_lt.1 h)))
  rw [map_inv₀, map_inv₀] at hw
  have := inv_lt_one_of_one_lt₀ hw
  rwa [inv_inv] at this

end G
end PadicSections

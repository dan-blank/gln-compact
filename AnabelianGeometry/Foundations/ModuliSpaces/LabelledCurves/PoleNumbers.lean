import AnabelianGeometry.Foundations.Curves.PoleNumbers.PoleNumberCount
import AnabelianGeometry.Foundations.Curves.SeriesEvaluation.ValuesAtPlace
import AnabelianGeometry.Foundations.Curves.PointsOverFiniteFields.FinitePoles
import AnabelianGeometry.Foundations.Curves.DivisorNormalForm.BasePoints
import AnabelianGeometry.Foundations.Curves.MovingDivisors.LargeReducedDivisor
import AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section

namespace PadicSections
namespace G
namespace ModCC1A

open B PoleOrderAtPlace

set_option linter.unusedSectionVars false

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem valAt_iff {V : HPlace k F} {f : F} (hf : f ∈ V.1) {a : k} : HR.ValAt V f a ↔ HValAt V f a :=
  ⟨fun h => h.1 hf, fun h => ⟨fun _ => h, fun h' => absurd hf h'⟩⟩

theorem valAt_exists (hF : IsFunField k F) (V : HPlace k F) (f : F) : ∃ a, HR.ValAt V f a := by
  by_cases hf : f ∈ V.1
  · exact ⟨UniformizerSeriesValues.ev V f, (valAt_iff hf).2
      (UniformizerSeriesValues.ev_spec (place_deg_eq_one_of_isAlgClosed₂ hF V) ((V.1.valuation_le_one_iff f).2 hf))⟩
  · exact ⟨0, fun h => absurd h hf, fun _ => rfl⟩

theorem deg_sum (hF : IsFunField k F) {n : ℕ} (S : Fin n → HPlace k F) (s : Finset (Fin n)) :
    HDiv.deg (∑ i ∈ s, Finsupp.single (S i) (1 : ℤ)) = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HDiv.deg]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, divisor_deg_add₈, ih, divisor_deg_single₂ hF, Finset.card_insert_of_notMem ha]
    push_cast; ring


theorem inj (hF : IsFunField k F) {n : ℕ} (S : Fin (n + 1) → HPlace k F) (hS : Function.Injective S)
    (m : ℕ) (hn : m + 1 ≤ n) {f : F} (hf : f ∈ LSp (PlaceMultipleDivisor₄ (S 0) (m : ℤ)))
    (h0 : ∀ i : Fin n, (S i.succ).1.valuation f < 1) : f = 0 := by
  classical
  set D : HDiv k F := PlaceMultipleDivisor₄ (S 0) (m : ℤ) - ∑ i : Fin n, Finsupp.single (S i.succ) (1 : ℤ) with hD
  have hdeg : D.deg < 0 := by
    rw [hD, divisor_deg_sub₈, PoleNumberCount.deg_placeMultiple hF, deg_sum hF (fun i : Fin n => S i.succ), Finset.card_univ,
      Fintype.card_fin]
    omega
  have hmem : f ∈ LSp D := by
    refine mem_riemannRochSpace_iff_inL₃.2 fun V t ht => ?_
    have hfL := mem_riemannRochSpace_iff_inL₃.1 hf V t ht
    rw [hD, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_finsetSum, Finset.sum_apply]
    simp only [Finsupp.single_apply]
    by_cases hex : ∃ i : Fin n, S i.succ = V
    · obtain ⟨i0, rfl⟩ := hex
      have hs : (∑ i : Fin n, if S i.succ = S i0.succ then (1 : ℤ) else 0) = 1 := by
        simp only [hS.eq_iff, Fin.succ_inj]
        simp
      have hz : PlaceMultipleDivisor₄ (S 0) (m : ℤ) (S i0.succ) = 0 := by
        rw [smul_single_apply, if_neg (fun h => Fin.succ_ne_zero i0 (hS h.symm))]
      rw [hs, hz, zero_sub, neg_neg, zpow_one]
      exact ht.2 f (h0 i0)
    · push Not at hex
      have hs : (∑ i : Fin n, if S i.succ = V then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => if_neg (hex i)
      rw [hs, sub_zero]
      exact hfL
  have := riemannRochSpace_eq_bot_of_deg_neg hF hdeg
  rw [this] at hmem
  exact (Submodule.mem_bot k).1 hmem

end ModCC1A
end G
end PadicSections

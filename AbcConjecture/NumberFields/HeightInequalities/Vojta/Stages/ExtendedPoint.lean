module
public import AbcConjecture.NumberFields.HeightInequalities.Vojta.Stages.StatementsAtPoint

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Vojta.Stages
open MvPolynomial NumberField Module AbcNumberFields.V.Rational
open AbcNumberFields.UniformInequality (lh lD)
open AbcNumberFields.V (evalAt)

namespace ExtendedPoint

variable {F : Type} [Field F] [NumberField F]

theorem logHouse_zero₅ : lh (0 : 𝓞 F) = 0 := by
  simp [lh, NumberField.house]

theorem logHouse_natCast_eq (laws : HouseLaws) (n : ℕ) : lh (n : 𝓞 F) = lp n := by
  simpa using ((laws F).2 0 0).2.2.2.2.2.2.2.2.2 n

theorem logHouse_one_eq_zero (laws : HouseLaws) : lh (1 : 𝓞 F) = 0 := by
  simpa [lp] using logHouse_natCast_eq (F := F) laws 1

theorem logHouse_prod_le₂ (laws : HouseLaws) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) :
    lh (∏ i ∈ s, g i) ≤ ∑ i ∈ s, lh (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logHouse_one_eq_zero laws]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [((laws F).2 (g a) (∏ i ∈ s, g i)).1]

theorem logHouse_pow_le₄ (laws : HouseLaws) (x : 𝓞 F) (n : ℕ) : lh (x ^ n) ≤ n * lh x := by
  simpa using logHouse_prod_le₂ laws (Finset.range n) (fun _ => x)

theorem logHouse_monomial_le (laws : HouseLaws) {σ : Type} (s : σ →₀ ℕ) (y : σ → 𝓞 F) {B : ℝ}
    (hB : ∀ j, lh (y j) ≤ B) : lh (s.prod fun j m => y j ^ m) ≤ Finsupp.degree s * B := by
  rw [Finsupp.prod, Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
  exact (logHouse_prod_le₂ laws _ _).trans (Finset.sum_le_sum fun j _ =>
    (logHouse_pow_le₄ laws _ _).trans (mul_le_mul_of_nonneg_left (hB j) (Nat.cast_nonneg _)))

theorem logHouse_sum_le₄ (laws : HouseLaws) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, lh (g i) ≤ B) : lh (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logHouse_zero₅, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((laws F).2 (g a) (∑ i ∈ s, g i)).2.1
    have h4 : max (lh (g a)) (lh (∑ i ∈ s, g i)) ≤ B + s.card :=
      max_le (by linarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]) h2
    linarith

theorem logHouse_det_le (laws : HouseLaws) {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ (𝓞 F)) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i j, lh (A i j) ≤ B) :
    lh A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have hterm : ∀ π : Equiv.Perm μ, lh (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤ Fintype.card μ * B := by
    intro π
    have hp : lh (∏ i, A (π i) i) ≤ Fintype.card μ * B :=
      (logHouse_prod_le₂ laws _ _).trans ((Finset.sum_le_sum fun i _ => h (π i) i).trans (by simp))
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rwa [hs, one_smul]
    · rwa [hs, Units.neg_smul, one_smul, ((laws F).2 _ 0).2.2.1]
  refine (logHouse_sum_le₄ laws _ _ (by positivity) fun π _ => hterm π).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_perm]

end ExtendedPoint

end AbcNumberFields.Extra.Vojta.Stages

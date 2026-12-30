import AbcConjecture.NumberFields.Vojta.Effective.ProductFormula.RationalFunctions
import AbcConjecture.NumberFields.Vojta.Effective.Bound.Lemmas
import AbcConjecture.NumberFields.Vojta.RationalFunctions.Lemmas
import AbcConjecture.NumberFields.Vojta.RationalFunctions.Houses

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.Gate
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcVojtaHyperbolicity AbcNumberFields.SharpDiscriminant.Rat AbcNumberFields.V.Rational Height
open AbcNumberFields.UniformInequality (lh lD)
open Fintype (card)

namespace BoundedAssemblyReduction

def quotBound (G : ℕ → ℕ) (g : ℕ) : ℕ := (g + 1) * (1 + G g * (g + 1) ^ 2 + g * (g + 1)) + G g * (g + 1) ^ 2

theorem bounded_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) (hg : g ≤ g') : Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem coverSize_mono {γ ι ζ φ : Type} {𝒜 : Cover γ ι ζ φ} {g g' : ℕ} (h : CoverSize g 𝒜) (hg : g ≤ g') :
    CoverSize g' 𝒜 :=
  ⟨bounded_mono h.1 hg, ⟨h.2.1.1.trans hg, fun k => bounded_mono (h.2.1.2 k) hg⟩,
    fun f i => ⟨(h.2.2.1 f i).1.trans hg, fun k => bounded_mono ((h.2.2.1 f i).2 k) hg⟩,
    fun f => ⟨(h.2.2.2 f).1.trans hg, fun k => bounded_mono ((h.2.2.2 f).2 k) hg⟩⟩

section Height
variable {F : Type} [Field F] [NumberField F]

theorem ht_pow_le (x : F) (i : ℕ) : ht (x ^ i) ≤ i * ht x := by
  induction i with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, ProductFormulaHeightLemmas.ht_one, le_refl]
  | succ i ih =>
    rw [pow_succ]
    have := ProductFormulaHeightLemmas.ht_mul_le (x ^ i) x
    push_cast
    linarith

theorem ht_sum_range_le (y : ℕ → F) (m : ℕ) :
    ht (∑ i ∈ Finset.range m, y i) ≤ ∑ i ∈ Finset.range m, (Real.log 2 + ht (y i)) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, ProductFormulaHeightLemmas.ht_zero, le_refl]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := ProductFormulaHeightLemmas.ht_add_le (∑ i ∈ Finset.range m, y i) (y m)
    linarith

theorem ht_evalAt_le {G : ℕ → ℕ} (hQ : QuotHeight G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded g P) (c : γ → F) (t : ι → F) {L : ℝ} (hc : ∀ i, ht (c i) ≤ L)
    (ht' : ∀ l, ht (t l) ≤ L) : ht (evalAt c t P) ≤ G g * (1 + (card γ + card ι) * L) := by
  have hq : QuotOfSize g (Sum.elim c t) (evalAt c t P) := by
    refine ⟨P, 1, hP, ⟨by simp, ?_⟩, by simp, ?_⟩
    · rw [support_one, Finset.sum_singleton]
      simpa using Nat.one_le_two_pow
    · rw [map_one, one_mul]
      rfl
  have h := hQ g F (γ ⊕ ι) (Sum.elim c t) _ hq
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  have h1 : ∑ i, ht (c i) ≤ card γ * L := by
    calc ∑ i, ht (c i) ≤ ∑ _i : γ, L := Finset.sum_le_sum fun i _ => hc i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ∑ l, ht (t l) ≤ card ι * L := by
    calc ∑ l, ht (t l) ≤ ∑ _l : ι, L := Finset.sum_le_sum fun l _ => ht' l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hG0 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  calc ht (evalAt c t P) ≤ G g * (1 + (∑ i, ht (c i) + ∑ l, ht (t l))) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hG0

theorem ht_evalRoot_le {G : ℕ → ℕ} (hQ : QuotHeight G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : BoundedPoly g P) (c : γ → F) (t : ι → F) (ϑ : F) {L : ℝ}
    (hL : 0 ≤ L) (hc : ∀ i, ht (c i) ≤ L) (ht' : ∀ l, ht (t l) ≤ L) (hϑ : ht ϑ ≤ L) :
    ht (evalRoot c t ϑ P) ≤ (g + 1) * (1 + G g * (1 + (card γ + card ι) * L) + g * L) := by
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hG0 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  set B : ℝ := 1 + G g * (1 + (card γ + card ι) * L) + g * L with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  unfold evalRoot
  rw [Polynomial.eval₂_eq_sum_range]
  have hterm : ∀ i ∈ Finset.range (P.natDegree + 1),
      Real.log 2 + ht (evalAt c t (P.coeff i) * ϑ ^ i) ≤ B := by
    intro i hi
    have hi' : (i : ℝ) ≤ g := by
      have := Finset.mem_range.mp hi
      exact_mod_cast (show i ≤ g by have := hP.1; omega)
    have h1 := ProductFormulaHeightLemmas.ht_mul_le (evalAt c t (P.coeff i)) (ϑ ^ i)
    have h2 := ht_pow_le ϑ i
    have h3 := ht_evalAt_le hQ (hP.2 i) c t hc ht'
    have h4 : (i : ℝ) * ht ϑ ≤ g * L := by
      have h0 : (0 : ℝ) ≤ ht ϑ := by
        unfold AbcVojtaHyperbolicity.ht
        exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    rw [hB]
    linarith
  have hdeg : ((P.natDegree + 1 : ℕ) : ℝ) ≤ g + 1 := by exact_mod_cast Nat.add_le_add_right hP.1 1
  calc ht (∑ i ∈ Finset.range (P.natDegree + 1), evalAt c t (P.coeff i) * ϑ ^ i)
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), (Real.log 2 + ht (evalAt c t (P.coeff i) * ϑ ^ i)) :=
        ht_sum_range_le _ _
    _ ≤ ∑ _i ∈ Finset.range (P.natDegree + 1), B := Finset.sum_le_sum hterm
    _ = ((P.natDegree + 1 : ℕ) : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (g + 1) * B := mul_le_mul_of_nonneg_right hdeg hB0

theorem ht_quot_le {G : ℕ → ℕ} (hQ : QuotHeight G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} {D : MvPolynomial (γ ⊕ ι) ℤ} (hP : BoundedPoly g P) (hD : Bounded g D)
    (hm : card γ + card ι ≤ g) {J : ℝ} (hJ : 1 ≤ J) (c : γ → F) (t : ι → F) (ϑ : F)
    (hc : ∀ i, ht (c i) ≤ (g + 1) * J) (ht' : ∀ l, ht (t l) ≤ (g + 1) * J) (hϑ : ht ϑ ≤ (g + 1) * J) :
    ht (evalRoot c t ϑ P / evalAt c t D) ≤ quotBound G g * J := by
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hG0 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ (g + 1) * J := by positivity
  have hm' : (card γ + card ι : ℝ) ≤ g := by exact_mod_cast hm
  have h1 := ht_evalRoot_le hQ hP c t ϑ hL hc ht' hϑ
  have h2 := ht_evalAt_le hQ hD c t hc ht'
  have h3 := ProductFormulaHeightLemmas.ht_div_le (evalRoot c t ϑ P) (evalAt c t D)
  have h4 : 1 + (card γ + card ι : ℝ) * ((g + 1) * J) ≤ (g + 1) ^ 2 * J := by
    have : (card γ + card ι : ℝ) * ((g + 1) * J) ≤ g * ((g + 1) * J) := mul_le_mul_of_nonneg_right hm' hL
    nlinarith
  have h5 : (G g : ℝ) * (1 + (card γ + card ι) * ((g + 1) * J)) ≤ G g * (g + 1) ^ 2 * J := by
    have := mul_le_mul_of_nonneg_left h4 hG0
    linarith
  have h6 : (1 : ℝ) + G g * (1 + (card γ + card ι) * ((g + 1) * J)) + g * ((g + 1) * J) ≤
      (1 + G g * (g + 1) ^ 2 + g * (g + 1)) * J := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ g + 1)
  unfold quotBound
  push_cast
  nlinarith

end Height

end BoundedAssemblyReduction

end AbcNumberFields.V.EffectiveHeightInequalities.Gate

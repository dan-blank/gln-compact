module
public import AbcConjecture.NumberFields.Vojta.GaussMap.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Gauss

open GaussHyp NumberField Height MvPolynomial Module

namespace BlockScaling

variable {ι B F : Type} [Fintype B] [Field F]

def blockChar (c : B → F) (k : B → ℕ) : F := ∏ b, c b ^ k b

theorem blockChar_add (c : B → F) (k m : B → ℕ) : blockChar c (k + m) = blockChar c k * blockChar c m := by
  simp [blockChar, pow_add, Finset.prod_mul_distrib]

theorem blockChar_zero (c : B → F) : blockChar c 0 = 1 := by
  simp [blockChar]

theorem blockChar_nsmul (c : B → F) (n : ℕ) (k : B → ℕ) : blockChar c (n • k) = blockChar c k ^ n := by
  simp only [blockChar, Pi.smul_apply, smul_eq_mul, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [mul_comm, pow_mul]

theorem blockChar_sum {α : Type} (c : B → F) (s : Finset α) (f : α → B → ℕ) :
    blockChar c (∑ i ∈ s, f i) = ∏ i ∈ s, blockChar c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [blockChar_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, blockChar_add, ih]

theorem blockChar_single [DecidableEq B] (c : B → F) (b : B) : blockChar c (Pi.single b 1) = c b := by
  rw [blockChar, Fintype.prod_eq_single b (fun b' hb' => by simp [hb'])]
  simp

theorem blockChar_weight [DecidableEq B] (c : B → F) (β : ι → B) (d : ι →₀ ℕ) :
    blockChar c (Finsupp.weight (fun l => (Pi.single (β l) 1 : B → ℕ)) d) = ∏ i ∈ d.support, c (β i) ^ d i := by
  rw [Finsupp.weight_apply, Finsupp.sum, blockChar_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [blockChar_nsmul, blockChar_single]

theorem aeval_scale [DecidableEq B] {β : ι → B} {p : MvPolynomial ι ℤ} {k : B → ℕ}
    (hp : p.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) (c : B → F) (x : ι → F) :
    aeval (fun l => c (β l) * x l) p = blockChar c k * aeval x p := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← hp (mem_support_iff.mp hd), blockChar_weight]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

omit [Fintype B] in
theorem isWeightedHomogeneous_pderiv [DecidableEq B] [DecidableEq ι] {β : ι → B} {p : MvPolynomial ι ℤ} {k : B → ℕ}
    (hp : p.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) (l : ι) :
    (pderiv l p).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) (k - Pi.single (β l) 1) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h := hp (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single] at h
  simp only [one_smul] at h
  rw [← h, add_tsub_cancel_right]

omit [Fintype B] in
theorem single_le_of_pderiv_ne_zero [DecidableEq B] [DecidableEq ι] {β : ι → B} {p : MvPolynomial ι ℤ} {k : B → ℕ}
    (hp : p.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) {l : ι} (h0 : pderiv l p ≠ 0) :
    (Pi.single (β l) 1 : B → ℕ) ≤ k := by
  obtain ⟨d, hd⟩ := ne_zero_iff.mp h0
  rw [coeff_pderiv] at hd
  have h := hp (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single] at h
  simp only [one_smul] at h
  rw [← h]
  exact le_add_self

theorem aeval_scale_pderiv [DecidableEq B] [DecidableEq ι] {β : ι → B} {p : MvPolynomial ι ℤ} {k : B → ℕ}
    (hp : p.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) (c : B → F) (x : ι → F) (l : ι) :
    c (β l) * aeval (fun l => c (β l) * x l) (pderiv l p) = blockChar c k * aeval x (pderiv l p) := by
  by_cases h0 : pderiv l p = 0
  · simp [h0]
  rw [aeval_scale (isWeightedHomogeneous_pderiv hp l), ← mul_assoc, ← blockChar_single c (β l), ← blockChar_add,
    add_tsub_cancel_of_le (single_le_of_pderiv_ne_zero hp h0)]

theorem blockChar_ne_zero {c : B → F} (hc : ∀ b, c b ≠ 0) (k : B → ℕ) : blockChar c k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun b _ => pow_ne_zero _ (hc b)

end BlockScaling

open BlockScaling

theorem small_of_le {ι B : Type} [DecidableEq B] {β : ι → B} {e e' : ℕ} (h : e ≤ e') {H : MvPolynomial ι ℤ}
    (hH : Small β e H) : Small β e' H :=
  ⟨hH.1, hH.2.1.trans h, fun α => (hH.2.2 α).trans h⟩

theorem small_X {ι B : Type} [DecidableEq B] (β : ι → B) {e : ℕ} (he : 1 ≤ e) (s : ι) : Small β e (X s) := by
  refine ⟨⟨_, isWeightedHomogeneous_X ℤ _ s⟩, (totalDegree_X s).trans_le he, fun α => ?_⟩
  classical
  rw [coeff_X]
  split_ifs <;> simp [he]

end AbcNumberFields.V.Gauss

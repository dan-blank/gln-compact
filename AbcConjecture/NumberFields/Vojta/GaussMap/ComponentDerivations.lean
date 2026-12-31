module

public import AbcConjecture.NumberFields.Vojta.GaussMap.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Gauss
open GaussHyp AbcVojtaHyperbolicity MvPolynomial

namespace Exit

variable {S : System} {lead : S.B → S.σ}

abbrev blockWeight (S : System) (s : S.σ) : S.B → ℕ := Pi.single (S.β (.inl s)) 1

def freeBlocks (S : System) : Finset S.B := Finset.univ.image fun s => S.β (.inl s)

def leadPad (S : System) (lead : S.B → S.σ) (D : ℕ) (α : S.σ →₀ ℕ) : S.σ →₀ ℕ :=
  ∑ b ∈ freeBlocks S, Finsupp.single (lead b) (D - Finsupp.weight (blockWeight S) α b)

def homogenize (S : System) (lead : S.B → S.σ) (p : MvPolynomial S.σ ℤ) : MvPolynomial S.σ ℤ :=
  ∑ α ∈ p.support, monomial (α + leadPad S lead p.totalDegree α) (p.coeff α)

theorem weight_apply_le (α : S.σ →₀ ℕ) (b : S.B) :
    Finsupp.weight (blockWeight S) α b ≤ α.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, blockWeight, Pi.single_apply]
  refine Finset.sum_le_sum fun s _ => ?_
  split_ifs <;> simp

theorem weight_apply_eq_zero (α : S.σ →₀ ℕ) {b : S.B} (hb : b ∉ freeBlocks S) :
    Finsupp.weight (blockWeight S) α b = 0 := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, blockWeight, Pi.single_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [if_neg, mul_zero]
  rintro rfl
  exact hb (Finset.mem_image_of_mem _ (Finset.mem_univ s))

theorem weight_leadPad (hl : S.IsLead lead) (D : ℕ) (α : S.σ →₀ ℕ) (b : S.B) :
    Finsupp.weight (blockWeight S) (leadPad S lead D α) b =
      if b ∈ freeBlocks S then D - Finsupp.weight (blockWeight S) α b else 0 := by
  rw [leadPad, map_sum, Finset.sum_apply]
  rw [Finset.sum_congr rfl (g := fun b' => if b = b' then D - Finsupp.weight (blockWeight S) α b' else 0)]
  · exact Finset.sum_ite_eq _ _ _
  intro b' hb'
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hb'
  rw [Finsupp.weight_single, Pi.smul_apply, blockWeight, hl s, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

theorem isWeightedHomogeneous_homogenize (hl : S.IsLead lead) (p : MvPolynomial S.σ ℤ) :
    (homogenize S lead p).IsWeightedHomogeneous (blockWeight S)
      (fun b => if b ∈ freeBlocks S then p.totalDegree else 0) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun α hα => isWeightedHomogeneous_monomial _ _ _ ?_
  funext b
  rw [map_add, Pi.add_apply, weight_leadPad hl]
  split_ifs with hb
  · exact Nat.add_sub_cancel' ((weight_apply_le α b).trans (le_totalDegree hα))
  · rw [weight_apply_eq_zero α hb]

theorem aeval_homogenize {A : Type*} [CommRing A] (y : S.σ → A) (hy : ∀ s, y (lead (S.β (.inl s))) = 1)
    (p : MvPolynomial S.σ ℤ) : aeval y (homogenize S lead p) = aeval y p := by
  conv_rhs => rw [p.as_sum]
  rw [homogenize, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  suffices h : (leadPad S lead p.totalDegree α).prod (fun i k => y i ^ k) = 1 by rw [h, mul_one]
  refine Finset.prod_eq_one fun i hi => ?_
  dsimp only
  obtain ⟨b, hb, hib⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hi)
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hb
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hib), hy s, one_pow]

end Exit

end AbcNumberFields.V.Gauss

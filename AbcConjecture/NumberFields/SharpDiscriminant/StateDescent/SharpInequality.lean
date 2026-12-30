module
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.Defs

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.StateDescentLemmas
open AbcNumberFields AbcNumberFields.SharpDiscriminant.Core MvPolynomial NumberField IsDedekindDomain

namespace SharpInequalityFromStates

theorem card_support_le {s κ : ℕ} {H : MvPolynomial (Fin s) ℤ} (h : H.totalDegree ≤ κ) : H.support.card ≤ (κ + 1) ^ s := by
  have := Finset.card_le_card_of_injOn (s := H.support) (t := Fintype.piFinset fun _ : Fin s => Finset.range (κ + 1))
    (fun a => (a : Fin s → ℕ)) (fun a ha => ?_) fun a _ b _ e => DFunLike.coe_injective e
  · simpa using this
  · refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ?_))
    exact (monomial_le_degreeOf i ha).trans ((degreeOf_le_totalDegree H i).trans h)

variable {d : ℕ} {G : ℕ → ℕ} {thr : ℕ → ℕ → ℕ} {F : Type} [Field F] [NumberField F] {x₀ : F}

end SharpInequalityFromStates
open SharpInequalityFromStates

end AbcNumberFields.SharpDiscriminant.StateDescentLemmas

module
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.Statements

@[expose] public section

noncomputable section

namespace AbcNumberFields.SharpDiscriminant.Aux

namespace HenselBall

open MvPolynomial WittJetsTheory

section Recursion

def seqRec {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then seqRec step k else 0) j
termination_by j

theorem seqRec_eq {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (hstep : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    seqRec step j = step (seqRec step) j := by
  rw [seqRec]
  exact hstep _ _ _ fun k hk => by simp [hk]

end Recursion

section Degree

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem totalDegree_pderiv_le {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hb))
  have e := tsub_add_cancel_of_le (tsub_le_self : b - Finsupp.single i 1 ≤ b)
  conv_rhs => rw [← e]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _

end Degree

section Basic

theorem tr_coeff_eq {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (Iso.tr j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl

end Basic

end HenselBall

end AbcNumberFields.SharpDiscriminant.Aux

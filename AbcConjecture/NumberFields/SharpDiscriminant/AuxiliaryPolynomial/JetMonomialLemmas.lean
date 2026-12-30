module
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.Statements

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Aux.JetMonomialLemmas
open MvPolynomial WittJetsTheory AbcFoundations.WittJets.WittPolynomials AbcNumberFields.SharpDiscriminant.Aux

section Weight
variable {p : ℕ}

theorem weight_eq_sum {σ : Type} [Fintype σ] (w : σ → ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight w b = ∑ v, b v * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul]

theorem weight_mono {σ : Type} [Fintype σ] {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (b : σ →₀ ℕ) :
    Finsupp.weight w b ≤ Finsupp.weight w' b := by
  rw [weight_eq_sum, weight_eq_sum]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

theorem coordWeight_le_jetWeight {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : wD p i v ≤ wW p v := by
  unfold wD wW
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _

variable [Fact p.Prime]

theorem apply_le_weight_jetWeight {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) (v : Fin s × Fin m) :
    b v ≤ Finsupp.weight (wW p) b := by
  have hv : 0 < wW p v := by
    unfold wW
    exact Nat.mul_pos (Nat.succ_pos _) (pow_pos (Fact.out : p.Prime).pos _)
  rw [weight_eq_sum]
  calc b v ≤ b v * wW p v := Nat.le_mul_of_pos_right _ hv
    _ ≤ ∑ u, b u * wW p u :=
      Finset.single_le_sum (f := fun u => b u * wW p u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)

theorem finite_weight_le (s m N : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (wW p) b ≤ N}.Finite := by
  refine (Set.finite_range fun f : Fin s × Fin m → Fin (N + 1) =>
    Finsupp.equivFunOnFinite.symm fun v => (f v : ℕ)).subset fun b hb => ?_
  refine ⟨fun v => ⟨b v, Nat.lt_succ_of_le ((apply_le_weight_jetWeight b v).trans hb)⟩, ?_⟩
  ext v
  simp

end Weight

end AbcNumberFields.SharpDiscriminant.Aux.JetMonomialLemmas

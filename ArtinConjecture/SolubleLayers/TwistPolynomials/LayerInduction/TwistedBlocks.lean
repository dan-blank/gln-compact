import ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.Independence
noncomputable section
namespace ArtinSoluble.G.LayerInduction
open Matrix Charts Sum
variable {F P B Δ σ σ' : Type} [Field F] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [CommGroup Δ] [Fintype Δ] [DecidableEq Δ]
  {cB : B → B} {r : ℕ}

variable [IsAlgClosed F]

theorem Above.transpose {g : Matrix B B F} {G} (h : Above (Δ := Δ) g G) : Above gᵀ Gᵀ :=
  ⟨fun _ _ _ _ _ => h.inv .., fun q q' k => (circ_sum (fun k l => G (q', k) (q, l)) (h.inv _ _) k k).trans (h.push ..)⟩

variable [CharZero F]

theorem Above.rank {g : Matrix B B F} {G} (h : Above (Δ := Δ) g G) :
    G.rank = g.rank + ((Fintype.card Δ : F) • G - g.submatrix Prod.fst Prod.fst).rank := by
  have m0 : (Fintype.card Δ : F) ≠ 0 := by simp
  refine le_antisymm ?_ ?_
  · refine le_trans ?_ ((rank_add _ _).trans (add_le_add (rank_submatrix_le g Prod.fst Prod.fst) le_rfl))
    simpa using rank_smul (Fintype.card Δ : F)⁻¹ ((Fintype.card Δ : F) • G)
  let E : Matrix (B × Δ) (B × Δ) F := (1 : Matrix B B F).submatrix Prod.fst Prod.fst
  have GE : G * E = g.submatrix Prod.fst Prod.fst := by ext ⟨q, k⟩ x; simp [E, mul_apply, one_apply, Fintype.sum_prod_type_right, h.push]
  have EG : E * G = g.submatrix Prod.fst Prod.fst := by
    ext x ⟨q, k⟩; simpa [E, mul_apply, one_apply, Fintype.sum_prod_type_right] using h.transpose.push q x.1 k
  have Eg : E * g.submatrix (Prod.fst : B × Δ → B) (Prod.fst : B × Δ → B) = (Fintype.card Δ : F) • g.submatrix Prod.fst Prod.fst := by
    ext x y; simp [E, mul_apply, one_apply, Fintype.sum_prod_type]
  have le : g.rank ≤ _ := rank_submatrix_le (g.submatrix (Prod.fst : B × Δ → B) (Prod.fst : B × Δ → B)) (·, 1) (·, 1)
  refine (add_le_add le le_rfl).trans ?_
  generalize g.submatrix (Prod.fst : B × Δ → B) (Prod.fst : B × Δ → B) = N at *
  generalize (Fintype.card Δ : F) = m at *
  unfold Matrix.rank
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, (Submodule.eq_bot_iff (_ ⊓ _)).2, finrank_bot, add_zero]
  · refine Submodule.finrank_mono (sup_le ?_ ?_) <;> rintro _ ⟨v, rfl⟩
    exacts [⟨E *ᵥ v, by simp [GE]⟩, ⟨m • v - E *ᵥ v, by simp [GE, mulVec_sub, mulVec_smul]⟩]
  · rintro _ ⟨⟨u, rfl⟩, v, e⟩
    have : E *ᵥ (m • G - N) *ᵥ v = E *ᵥ N *ᵥ u := congrArg _ e
    simpa [mul_sub, EG, Eg, smul_mulVec, m0] using this.symm

variable [Uncountable F]

end ArtinSoluble.G.LayerInduction

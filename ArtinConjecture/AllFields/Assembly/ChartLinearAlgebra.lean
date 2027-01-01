import ArtinConjecture.AllFields.Assembly.NullHomotopy.Defs
noncomputable section
open CategoryTheory MonoidalCategory TensorProduct IsLocalRing
namespace ArtinAllFields.Top.ChartAux
variable {Λ Γ M N : Type} [CommRing Λ] [Group Γ] [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] {I : Ideal Λ}

theorem nakayama (hI : IsNilpotent I) (U : Submodule Λ M) (h : ∀ x, ∃ u ∈ U, x - u ∈ I • (⊤ : Submodule Λ M)) : U = ⊤ := by
  have h1 : U ⊔ I • ⊤ = ⊤ := eq_top_iff.2 fun x _ => by
    obtain ⟨u, hu, hx⟩ := h x
    exact Submodule.mem_sup.2 ⟨u, hu, _, hx, by abel⟩
  have h2 : ∀ n : ℕ, ⊤ ≤ U ⊔ I ^ n • ⊤ := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans (sup_le le_sup_left ?_)
      conv_lhs => rw [← h1]
      rw [Submodule.smul_sup, pow_succ, Submodule.mul_smul]
      exact sup_le_sup_right Submodule.smul_le_right _
  obtain ⟨n, hn⟩ := hI
  simpa [hn] using h2 n

theorem one_tmul_eq_zero [IsLocalRing Λ] (x : M) :
    (1 : ResidueField Λ) ⊗ₜ[Λ] x = 0 ↔ x ∈ maximalIdeal Λ • (⊤ : Submodule Λ M) := by
  change (1 : Λ ⧸ maximalIdeal Λ) ⊗ₜ[Λ] x = 0 ↔ _
  rw [← (quotTensorEquivQuotSMul M (maximalIdeal Λ)).map_eq_zero_iff, quotTensorEquivQuotSMul_mk_one_tmul,
    Submodule.Quotient.mk_eq_zero]

end ArtinAllFields.Top.ChartAux

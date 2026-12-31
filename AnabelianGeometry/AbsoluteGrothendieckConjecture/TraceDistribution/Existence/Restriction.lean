import AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Existence.Statements

namespace AbsoluteGrothendieck.SecondMomentModules.T1
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem transfer_eq_pow_index_of_conj_invariant {G A : Type} [Group G] [CommGroup A] (H : Subgroup G) [hH : H.Normal]
    [H.FiniteIndex] (ϕ : H →* A) (hϕ : ∀ (g : G) (x y : H), (y : G) = g * x * g⁻¹ → ϕ y = ϕ x)
    (x : H) : ϕ.transfer (x : G) = ϕ x ^ H.index := by
  classical
  letI := H.fintypeQuotientOfFiniteIndex
  let T : H.LeftTransversal := default
  rw [MonoidHom.transfer_def ϕ T]
  dsimp only [Subgroup.leftTransversals.diff]
  have hfix : ∀ q : G ⧸ H, ((x : G))⁻¹ • q = q := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H a =>
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
      have := hH.conj_mem (x : G) x.2 a⁻¹
      simpa [mul_assoc] using this
  rw [Finset.prod_eq_pow_card (b := ϕ x)]
  · rw [Finset.card_univ, Subgroup.index, Nat.card_eq_fintype_card]
  · intro q _
    apply hϕ ((T.2.leftQuotientEquiv q : G))⁻¹
    simp only
    rw [Subgroup.smul_apply_eq_smul_apply_inv_smul, hfix, smul_eq_mul]
    group

section Group
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]

theorem finite_quotient_subgroupOf_of_isOpen₂ (N N' : Subgroup F) (hN : IsOpen (N : Set F))
    (hN' : IsOpen (N' : Set F)) : Finite (N ⧸ N'.subgroupOf N) := by
  have hK : IsOpen ((N'.subgroupOf N : Subgroup N) : Set N) := by
    rw [Subgroup.coe_subgroupOf]
    exact hN'.preimage continuous_subtype_val
  exact Subgroup.quotient_finite_of_isOpen' N (N'.subgroupOf N) hN hK

end Group

end
end AbsoluteGrothendieck.SecondMomentModules.T1

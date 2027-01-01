import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02

namespace AbsoluteGrothendieck.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem relIndex_mul_le_card_of_disjoint_cosets {G α : Type} [Group G] [Fintype α] (H K : Subgroup G) (S : G → Finset α) (T : Finset α)
    (N : ℕ) (hN : ∀ r ∈ K, N ≤ (S r).card) (hT : ∀ r ∈ K, S r ⊆ T)
    (hd : ∀ r ∈ K, ∀ r' ∈ K, ∀ x, x ∈ S r → x ∈ S r' → r⁻¹ * r' ∈ H) :
    H.relIndex K * N ≤ T.card := by
  classical
  rcases Nat.eq_zero_or_pos (H.relIndex K) with h0 | hpos
  · simp [h0]
  have hfin : Finite (K ⧸ H.subgroupOf K) := Nat.finite_of_card_ne_zero hpos.ne'
  letI := Fintype.ofFinite (K ⧸ H.subgroupOf K)
  have hc : H.relIndex K = Fintype.card (K ⧸ H.subgroupOf K) := by
    rw [Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]
  let f : (K ⧸ H.subgroupOf K) → Finset α := fun c => S ((Quotient.out c : K) : G)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (K ⧸ H.subgroupOf K))) f := by
    intro c _ c' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    apply hne
    have h1 := hd _ (Quotient.out c).2 _ (Quotient.out c').2 x hx hx'
    rw [← Quotient.out_eq c, ← Quotient.out_eq c']
    exact QuotientGroup.eq.mpr (by simpa [Subgroup.mem_subgroupOf] using h1)
  calc H.relIndex K * N = ∑ _c : K ⧸ H.subgroupOf K, N := by simp [hc]
    _ ≤ ∑ c : K ⧸ H.subgroupOf K, (f c).card := Finset.sum_le_sum fun c _ => hN _ (Quotient.out c).2
    _ = (Finset.univ.biUnion f).card := (Finset.card_biUnion hdisj).symm
    _ ≤ T.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun c _ => hT _ (Quotient.out c).2)

variable {X : Ctx p} {A : Arith X} 

end
end AbsoluteGrothendieck.LevelTower.Cn

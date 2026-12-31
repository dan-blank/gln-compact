import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.LatticePushforward
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.CosetVanishing
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.OrbitSums.OrbitSum

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]

theorem norm_mul_dist_le_of_coset_bound (Q : Dist p F) (K : Subgroup F)
    (hK : IsOpen (K : Set F)) (g : LocallyConstant F ℂ_[p]) (hg : ∀ x, ∀ k ∈ K, g (x * k) = g x)
    (hg1 : ∀ x, ‖g x‖ ≤ 1) (c : ℂ_[p]) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ z, g z ≠ 0 → ∀ f : LocallyConstant F ℂ_[p], IsInd p f {x | z⁻¹ * x ∈ K} →
      ‖c * Q f‖ ≤ B) : ‖c * Q g‖ ≤ B := by
  classical
  have : Finite (F ⧸ K) := Subgroup.quotient_finite_of_isOpen K hK
  have := Fintype.ofFinite (F ⧸ K)
  have hKc : IsClopen (K : Set F) := ⟨K.isClosed_of_isOpen hK, hK⟩
  have hcl : ∀ a : F, IsClopen {x | a⁻¹ * x ∈ K} := fun a =>
    hKc.preimage (continuous_const.mul continuous_id)
  let ind : F ⧸ K → LocallyConstant F ℂ_[p] := fun q =>
    LocallyConstant.charFn ℂ_[p] (hcl (Quotient.out q))
  have hind : ∀ q x, ind q x = if (QuotientGroup.mk x : F ⧸ K) = q then 1 else 0 := by
    intro q x
    simp only [ind, LocallyConstant.coe_charFn, Set.indicator_apply, Set.mem_setOf_eq,
      Pi.one_apply]
    congr 1
    apply propext
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    exact eq_comm
  have hdec : g = ∑ q, g (Quotient.out q) • ind q := by
    apply LocallyConstant.coe_injective
    have := map_sum (LocallyConstant.coeFnAddMonoidHom (X := F) (Y := ℂ_[p]))
      (fun q => g (Quotient.out q) • ind q) Finset.univ
    have h3 : (⇑(∑ q, g (Quotient.out q) • ind q) : F → ℂ_[p]) =
        ∑ q, ⇑(g (Quotient.out q) • ind q) := this
    rw [h3]
    funext x
    simp only [Finset.sum_apply]
    symm
    refine (Fintype.sum_eq_single (QuotientGroup.mk x : F ⧸ K) fun q hq => ?_).trans ?_
    · rw [LocallyConstant.coe_smul, Pi.smul_apply, hind, if_neg (Ne.symm hq), smul_zero]
    · rw [LocallyConstant.coe_smul, Pi.smul_apply, hind, if_pos rfl, smul_eq_mul, mul_one]
      have h1 : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk x : F ⧸ K)) : F ⧸ K) =
          QuotientGroup.mk x := QuotientGroup.out_eq' _
      rw [QuotientGroup.eq] at h1
      have h2 := hg x _ (K.inv_mem h1)
      rw [show x * ((Quotient.out (QuotientGroup.mk x : F ⧸ K))⁻¹ * x)⁻¹ =
        Quotient.out (QuotientGroup.mk x : F ⧸ K) by group] at h2
      exact h2
  rw [hdec, map_sum, Finset.mul_sum]
  apply orb_norm_sum_le p _ _ _ hB
  intro q _
  rw [map_smul, smul_eq_mul, show c * (g (Quotient.out q) * Q (ind q)) =
    g (Quotient.out q) * (c * Q (ind q)) by ring, norm_mul]
  by_cases hq : g (Quotient.out q) = 0
  · rw [hq, norm_zero, zero_mul]; exact hB
  · refine (mul_le_of_le_one_left (norm_nonneg _) (hg1 _)).trans (h _ hq (ind q) (fun x => ?_))
    simp only [ind, LocallyConstant.coe_charFn, Set.indicator_apply]
    constructor
    · intro hx; rw [if_pos hx]; rfl
    · intro hx; rw [if_neg hx]

theorem cell_subset_cell_of_le {ι : Type} {k n : ℕ} (h : k ≤ n) (a : Lat p ι) : cell p n a ⊆ cell p k a := by
  intro x hx i
  refine (hx i).trans ?_
  apply zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  simpa using h

end Group
end
end AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent

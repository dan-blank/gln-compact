import AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.WeightEndomorphism.LargerPowers

namespace AbsoluteGrothendieck.SecondMomentModules.TraceDistributionInvariance
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
open scoped Pointwise
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Red
variable {F : Type} [Group F] [TopologicalSpace F]

def openCosetIndicator [IsTopologicalGroup F] (K : Subgroup F) (hK : IsOpen (K : Set F)) (a : F) :
    LocallyConstant F ℂ_[p] :=
  LocallyConstant.charFn ℂ_[p]
    (show IsClopen {x | a⁻¹ * x ∈ K} from
      IsClopen.preimage (show IsClopen (K : Set F) from ⟨K.isClosed_of_isOpen hK, hK⟩)
        (continuous_const.mul continuous_id))

theorem isInd_openCosetIndicator [IsTopologicalGroup F] (K : Subgroup F) (hK : IsOpen (K : Set F)) (a : F) :
    IsInd p (openCosetIndicator p K hK a) {x | a⁻¹ * x ∈ K} := by
  classical
  intro x
  simp only [openCosetIndicator, LocallyConstant.coe_charFn, Set.indicator_apply]
  constructor
  · intro hx; rw [if_pos hx]; rfl
  · intro hx; rw [if_neg hx]

theorem distribution_eq_sum_openCosetIndicator [IsTopologicalGroup F] (Q : Dist p F) (K : Subgroup F) (hK : IsOpen (K : Set F))
    [Fintype (F ⧸ K)] (g : LocallyConstant F ℂ_[p]) (hg : ∀ x, ∀ k ∈ K, g (x * k) = g x) :
    Q g = ∑ q : F ⧸ K, g (Quotient.out q) * Q (openCosetIndicator p K hK (Quotient.out q)) := by
  classical
  have hind : ∀ (q : F ⧸ K) x, openCosetIndicator p K hK (Quotient.out q) x =
      if (QuotientGroup.mk x : F ⧸ K) = q then 1 else 0 := by
    intro q x
    simp only [openCosetIndicator, LocallyConstant.coe_charFn, Set.indicator_apply, Set.mem_setOf_eq,
      Pi.one_apply]
    congr 1
    apply propext
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    exact eq_comm
  have hdec : g = ∑ q : F ⧸ K, g (Quotient.out q) • openCosetIndicator p K hK (Quotient.out q) := by
    apply LocallyConstant.coe_injective
    have := map_sum (LocallyConstant.coeFnAddMonoidHom (X := F) (Y := ℂ_[p]))
      (fun q : F ⧸ K => g (Quotient.out q) • openCosetIndicator p K hK (Quotient.out q)) Finset.univ
    have h3 : (⇑(∑ q : F ⧸ K, g (Quotient.out q) • openCosetIndicator p K hK (Quotient.out q)) : F → ℂ_[p]) =
        ∑ q : F ⧸ K, ⇑(g (Quotient.out q) • openCosetIndicator p K hK (Quotient.out q)) := this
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
  conv_lhs => rw [hdec]
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, smul_eq_mul]

end Red

end
end AbsoluteGrothendieck.SecondMomentModules.TraceDistributionInvariance

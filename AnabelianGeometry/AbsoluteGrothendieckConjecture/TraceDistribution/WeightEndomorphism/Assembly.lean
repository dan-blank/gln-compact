import AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statements.IntermediateStatements

namespace AbsoluteGrothendieck.SecondMomentModules
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]

theorem index_ne_zero_of_isOpen₂ (N : Subgroup F) (hN : IsOpen (N : Set F)) : N.index ≠ 0 := by
  haveI := Subgroup.quotient_finite_of_isOpen N hN
  exact Subgroup.index_ne_zero_of_finite

theorem coset_clopen (N : Subgroup F) (hN : IsOpen (N : Set F)) (d : F) :
    IsClopen {x : F | d⁻¹ * x ∈ N} := by
  have hc : Continuous fun x : F => d⁻¹ * x := continuous_const.mul continuous_id
  exact ⟨(Subgroup.isClosed_of_isOpen N hN).preimage hc, hN.preimage hc⟩

theorem exists_locallyConstant_isInd_coset (N : Subgroup F) (hN : IsOpen (N : Set F)) (d : F) :
    ∃ f : LocallyConstant F ℂ_[p], IsInd p f {x | d⁻¹ * x ∈ N} := by
  classical
  refine ⟨LocallyConstant.charFn ℂ_[p] (coset_clopen N hN d), fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [LocallyConstant.coe_charFn]
    exact Set.indicator_of_mem hx _
  · rw [LocallyConstant.coe_charFn]
    simp only [Set.indicator, if_neg hx]

end Group

end
end AbsoluteGrothendieck.SecondMomentModules

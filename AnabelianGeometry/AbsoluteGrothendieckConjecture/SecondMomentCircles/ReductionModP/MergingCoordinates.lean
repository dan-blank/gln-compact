import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.ReductionModP.BinomialFunctions

namespace AbsoluteGrothendieck.SecondMomentDistributions.ReductionModP₃
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

theorem mp_lc_sum_apply {X ι Y : Type} [TopologicalSpace X] [AddCommMonoid Y] (s : Finset ι)
    (f : ι → LocallyConstant X Y) (x : X) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LocallyConstant.add_apply, ih]

end
end AbsoluteGrothendieck.SecondMomentDistributions.ReductionModP₃

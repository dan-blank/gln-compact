import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.InvariantComparison

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.R

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem map_sum_of_additive_on_subfield {F : Subfield Cp} (l : Cp → Cp) (hadd : ∀ x ∈ F, ∀ z ∈ F, l (x + z) = l x + l z)
    {ι : Type*} (s : Finset ι) (x : ι → Cp) (hx : ∀ i ∈ s, x i ∈ F) :
    l (∑ i ∈ s, x i) = ∑ i ∈ s, l (x i) := by
  classical
  have h0 : l 0 = 0 := by
    have := hadd 0 (zero_mem F) 0 (zero_mem F)
    rw [add_zero] at this
    have h2 : l 0 + l 0 - l 0 = l 0 - l 0 := by rw [← this]
    simpa using h2
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hadd _ (hx a (Finset.mem_insert_self _ _)) _
        (sum_mem fun i hi => hx i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hx i (Finset.mem_insert_of_mem hi)]

theorem map_sub_of_additive_on_subfield {F : Subfield Cp} (l : Cp → Cp) (hadd : ∀ x ∈ F, ∀ z ∈ F, l (x + z) = l x + l z)
    {x z : Cp} (hx : x ∈ F) (hz : z ∈ F) : l (x - z) = l x - l z := by
  have := hadd (x - z) (sub_mem hx hz) z hz
  rw [sub_add_cancel] at this
  rw [this]; ring

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.R

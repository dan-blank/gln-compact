import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.BaseData
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormStatements

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

noncomputable section

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem bddAbove_range_of_eq_zero_off_finset {ι : Type*} (f : ι → ℝ) (s : Finset ι) (hf0 : ∀ i, 0 ≤ f i)
    (hs : ∀ i, i ∉ s → f i = 0) : BddAbove (Set.range f) := by
  refine ⟨∑ i ∈ s, f i, ?_⟩
  rintro _ ⟨i, rfl⟩
  by_cases hi : i ∈ s
  · exact Finset.single_le_sum (fun j _ => hf0 j) hi
  · rw [hs i hi]
    exact Finset.sum_nonneg fun j _ => hf0 j

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

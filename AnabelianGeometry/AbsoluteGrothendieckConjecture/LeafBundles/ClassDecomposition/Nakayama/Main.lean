import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.Nakayama.FiniteGeneration

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem X_zero_mem_OP_top (S : W4Base p Cp G) : (MvPowerSeries.X 0 : S.PS) ∈ S.PolydiscTateAlgebra ⊤ := by
  refine Subring.mem_inf.2 ⟨?_, fun _ => Subfield.mem_top _⟩
  show MvPowerSeries.IsRestricted S.rad (MvPowerSeries.X 0 : S.PS)
  rw [MvPowerSeries.X]
  exact MvPowerSeries.isRestricted_monomial _ _ _

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition

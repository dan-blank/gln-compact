import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.Norm
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.LeafBundle
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.ActionOnGroupAlgebra
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.PadicComplexField

namespace AbsoluteGrothendieck.LeafBundles.LeafBundleExample

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem rankOneBase_T0 (P : discreteValuedGaloisData p Cp G) :
    (rankOneBase P).T ⊆ ((rankOneBase P).lat 0 : Set (padicRationalSpace p (rankOneBase P).h)) :=
  fun a ha => norm_le_one_of_lt_expConvergenceRadius a ((rankOneBase_gnorm P a).symm.trans_lt ha)

end

end AbsoluteGrothendieck.LeafBundles.LeafBundleExample

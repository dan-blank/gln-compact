import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.TraceDecomposition.Embeddings.TraceReduction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.TraceDecomposition.CoefficientAction.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.Assembly
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.Components
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.ComponentLemmas
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.FrobeniusPrimePowers
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.TaylorSeries
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.FixedFieldCase
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.AxLemmaDescent
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.KummerLemma
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerSpectralNormMultiplicative
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.IntegerApproximation

namespace AbsoluteGrothendieck.LeafBundles.Top

theorem componentBoundFiniteExtension_holds (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base p Cp G) : AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.componentBoundFiniteExtension S :=
  AbsoluteGrothendieck.LeafBundles.TraceDecomposition.componentBoundFiniteExtension_of_embeddingActs S fun F0 F h1 h2 h3 h4 h5 h6 =>
    AbsoluteGrothendieck.LeafBundles.TraceDecomposition.embeddingActsOnSpectralNorm_of_le S F0 F h1 h2 h3 h4 h5 h6

end AbsoluteGrothendieck.LeafBundles.Top

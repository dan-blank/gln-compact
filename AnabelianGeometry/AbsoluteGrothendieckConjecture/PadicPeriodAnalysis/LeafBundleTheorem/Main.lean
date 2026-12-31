import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Connection
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.FibreSurjectivity
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.ScalarCase

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem leafBundleDecomposes_of_exponentDecompositionExists (N : leafBundle S L Y) (hN : W4Norm S) (hD : S.sDom)
    (hna : levelConnectionProps N) (h6 : projectorLimitOfTriangular N) (h2 : fibreBijectiveOfTriangular N) (hdec : exponentDecompositionExists N) :
    leafBundleDecomposes N := by
  obtain ⟨XX, E, mx, hS, h1, h4⟩ := hdec
  obtain ⟨n6, hn6, H6⟩ := h6 hN XX E mx hS h1
  obtain ⟨n2, hn2, H2⟩ := h2 hN hD XX E mx hS h1
  obtain ⟨hsep, hpos, hsum, hblk, hcomp, hes⟩ := hS
  refine ⟨XX, hsep, E, mx, hpos, hsum, hblk, hcomp, hes, h1, h4, ?_⟩
  refine ⟨max n6 n2, le_trans hn6 (le_max_left _ _), fun n hn => ?_⟩
  have hn0 : L.n0 ≤ n := le_trans hn6 (le_trans (le_max_left _ _) hn)
  obtain ⟨hA1, hA2, hA3, -⟩ := hna n hn0
  refine ⟨levelConnection N n, hA1, hA2, hA3, ?_, ?_⟩
  · exact H6 n (le_trans (le_max_left _ _) hn)
  · exact H2 n (le_trans (le_max_right _ _) hn)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem

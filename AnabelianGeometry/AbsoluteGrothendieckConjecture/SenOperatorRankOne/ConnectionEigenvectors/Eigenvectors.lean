import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.Statements.VanishingClauses
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.Injectivity.Main

namespace AbsoluteGrothendieck.SenOperatorRankOne.ConnectionEigenvectors

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.LeafBundles.ClassDecomposition

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

variable {S}

theorem mono_C_mem (n : ℕ) (c : Cp) : S.mono 0 (MvPowerSeries.C c) ∈ S.A n ⊤ :=
  mono_mem_A_of_mem_lat_of_mem_OP (zero_mem _) (const_mem_OP c)

theorem mono_C_sub (a b : Cp) :
    S.mono 0 (MvPowerSeries.C (a - b)) = S.mono 0 (MvPowerSeries.C a) - S.mono 0 (MvPowerSeries.C b) := by
  rw [map_sub, sub_eq_add_neg, mono_add₂, mono_neg₂, ← sub_eq_add_neg]

variable {L : LeafData S} {Y : leafFunctionData S L}

variable (N : leafBundle S L Y) {n : ℕ} (hn : L.n0 ≤ n)
include hn

end

end AbsoluteGrothendieck.SenOperatorRankOne.ConnectionEigenvectors

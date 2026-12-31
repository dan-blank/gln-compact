import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Surjectivity.RootElements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Hasse.BinomialPowers

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG MvPowerSeries Filter
  Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

def monoZeroRingHom : S.PS →+* S.Ainf :=
  (Ideal.Quotient.mk (Ideal.span S.rel)).comp AddMonoidAlgebra.singleZeroRingHom

theorem monoZeroRingHom_apply (f : S.PS) : monoZeroRingHom S f = S.mono 0 f := rfl

theorem monoZeroRingHom_C (c : Cp) : monoZeroRingHom S (C c) = algebraMap Cp S.Ainf c := rfl

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf

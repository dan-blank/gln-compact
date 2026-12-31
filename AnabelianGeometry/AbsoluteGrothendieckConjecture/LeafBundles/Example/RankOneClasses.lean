import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.Norm
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.LeafBundle

namespace AbsoluteGrothendieck.LeafBundles.LeafBundleExample

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem rankOneBase_ι (P : discreteValuedGaloisData p Cp G) (x : ℤ_[p]) : (rankOneBase P).ι x = P.ιq (x : ℚ_[p]) := rfl

theorem rankOneBase_act (P : discreteValuedGaloisData p Cp G) (σ : G) (a : padicRationalSpace p (rankOneBase P).h)
    (i : Fin (rankOneBase P).h) :
    (rankOneBase P).act σ a i = ((P.chi σ : ℤ_[p]ˣ) : ℤ_[p]) * a i := rfl

end

end AbsoluteGrothendieck.LeafBundles.LeafBundleExample

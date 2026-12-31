import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Defs

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)

theorem isOpen_normalCore_of_isOpen₆ {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (D : Subgroup Q)
    (hD : IsOpen (D : Set Q)) : IsOpen (D.normalCore : Set Q) := by
  have : Finite (Q ⧸ D) := D.quotient_finite_of_isOpen hD
  have : D.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (D.normalCore_isClosed (D.isClosed_of_isOpen hD))

end ProPGrothendieck

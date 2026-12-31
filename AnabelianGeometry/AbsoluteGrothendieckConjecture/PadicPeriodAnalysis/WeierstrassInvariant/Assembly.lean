import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.LatticeRepresentation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Statements.Invariants

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.R

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem iota_int (y : ℤ_[p]) : ‖S.ι y‖ ≤ 1 := by
  refine PadicInt.denseRange_natCast.induction_on y
    (isClosed_le (continuous_norm.comp S.ι_cont) continuous_const) fun n => ?_
  show ‖S.ι (n : ℤ_[p])‖ ≤ 1
  rw [map_natCast]; exact IsUltrametricDist.norm_natCast_le_one Cp n

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.R

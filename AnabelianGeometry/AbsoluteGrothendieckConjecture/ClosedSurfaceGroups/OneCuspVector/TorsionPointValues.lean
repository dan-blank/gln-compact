import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LineRestriction.DivisibleCombination
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslation.ValueAtTorsionPoint
import AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.HolomorphicValues.SeparationOnLines

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Free AbsoluteGrothendieck.ConstantClassPlane.Line Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

theorem hol_es_beta (D : PB p h) (a : Fin h → ℤ_[p]) : Hol D.β (es (D.β a)) := fun _ _ =>
  ⟨{a}, fun _ => 1, by simp, fun _ _ => W72.conv_one⟩

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd

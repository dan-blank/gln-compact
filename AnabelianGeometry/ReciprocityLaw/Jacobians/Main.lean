import AnabelianGeometry.ReciprocityLaw.Jacobians.Averaging
import AnabelianGeometry.ReciprocityLaw.Jacobians.Correspondences
import AnabelianGeometry.ReciprocityLaw.Jacobians.CurveThroughOrigin
import AnabelianGeometry.ReciprocityLaw.Jacobians.Descent
import AnabelianGeometry.ReciprocityLaw.Jacobians.Hom
import AnabelianGeometry.ReciprocityLaw.Jacobians.LargeNumberField
import AnabelianGeometry.ReciprocityLaw.Jacobians.PushForward
import AnabelianGeometry.ReciprocityLaw.Jacobians.Quotient
import AnabelianGeometry.ReciprocityLaw.Jacobians.Torsion


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians

theorem homIsCorrespondence : HomIsCorrespondence :=
  homIsCorrespondence_of pushForward values torsionOfJacobian

theorem faltings_classGroups (hJ : JacobianExists) (hF : FaltingsHolds) : ProPGrothendieck.FW.F1 ∧ ProPGrothendieck.FW.F2 :=
  have h := faltingsNearOne_of hJ hF descent torsionOfJacobian homIsCorrespondence
  ⟨Average.semisimple h, Average.tate (correspondences_of pushForward) h⟩

theorem quotientOfJacobian (hJ : JacobianExists) (hF : FaltingsHolds) (hS : OntoSimple) :
    Motives.QuotientOfJacobian :=
  quotientOfJacobian_of hJ hF hS curveThroughOrigin torsionOfJacobian homIsCorrespondence

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians

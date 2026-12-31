import AnabelianGeometry.TeichmullerForms.Theta.Main
import AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Skoda
import AnabelianGeometry.TeichmullerForms.Transfer.Division.Sections


namespace MainClauses.AnabelianReciprocity.Forms.Transfer

theorem PeriodMap.evaluationsSpan {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F]
    (A : PeriodMap p F) : A.EvaluationsSpan :=
  Theta.evaluationsSpan A (A.division (Analytic.skoda F) (Siegel.uniqueness _ _))
    (A.fibreDivision (Analytic.skoda F) (Siegel.uniqueness _ _))

end MainClauses.AnabelianReciprocity.Forms.Transfer

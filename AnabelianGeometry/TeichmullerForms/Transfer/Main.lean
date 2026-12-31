import AnabelianGeometry.TeichmullerForms.Transfer.TeichmuellerCuspForms
import AnabelianGeometry.TeichmullerForms.Transfer.Division.Main
import AnabelianGeometry.TeichmullerForms.Transfer.FibreSeparation.Main
import AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Separation
import AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Boundary.Main
import AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Separation
import AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Skoda


namespace MainClauses.AnabelianReciprocity.Forms.Transfer

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F]

theorem Tower.extensions (T : Tower p F) (H : SiegelInputs p F) : T.Extensions where
  atP := T.separationAtP (fun z _ => T.isUnramified_tower (H.uniqueness _) z) (H.largeDerivatives _)
  fibre := T.fibreSeparation
  top := T.inequivalentSeparation_top T.fibreSeparation T.rootSeparation
  tower := T.inequivalentSeparation_tower T.fibreSeparation T.rootSeparation (H.uniqueness _)
  square := Analytic.squareInterpolation T H
  classes := Analytic.classSeparation T H

variable (p) in
theorem transferTheorem : TransferTheorem p := by
  intro g P I _ part hg hB h
  refine (Filter.eventually_all.2 fun i => ?_).mono fun k => evaluationsSpan_of_parts part
  obtain ⟨F, _, _, T, H, ⟨D⟩⟩ := h i
  exact D.spanOn hg hB (T.extensions H) (H.uniqueness _)
    (T.finiteOnLevels (Analytic.skoda F) (H.uniqueness _) D.x_mem (H.evaluationsSpan _) (T.extensions H).atP
      (T.boundaryApproximation (Analytic.skoda F) H.uniqueness H.largeDerivatives _ D.x_mem))

end MainClauses.AnabelianReciprocity.Forms.Transfer

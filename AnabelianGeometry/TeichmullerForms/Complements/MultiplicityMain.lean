import AnabelianGeometry.TeichmullerForms.Complements.Endomorphisms
import AnabelianGeometry.TeichmullerForms.Main


namespace MainClauses.AnabelianReciprocity.Forms

theorem multiplicityOne : MultiplicityOne :=
  @Multiplicity.multiplicityOne_of Rigidity.riemannExistence spectralDecomposition

end MainClauses.AnabelianReciprocity.Forms

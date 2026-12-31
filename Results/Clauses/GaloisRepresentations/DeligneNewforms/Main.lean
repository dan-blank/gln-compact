import Results.Clauses.GaloisRepresentations.DeligneNewforms.Assembly
import Results.Clauses.GaloisRepresentations.DeligneNewforms.DiscriminantNewform
import Results.Clauses.GaloisRepresentations.DeligneNewforms.DeterminantCharacter
import Results.Clauses.GaloisRepresentations.DeligneNewforms.ArtinType
import Results.Clauses.GaloisRepresentations.DeligneNewforms.IntegralFrobenius
import Results.Clauses.AutomorphicForms.Newforms.Main
import Results.Clauses.GaloisRepresentations.CompatibleSystems.Main
import Results.Clauses.LFunctions.SerreFactors.PolesConductorMain


open MainClauses.ArithmeticGeometry.Deligne Collection.Top in
theorem MainClauses.ArithmeticGeometry.deligne_main : Newforms :=
  glue ⟨LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal, reciprocity.1, reciprocity.2.2.2.2.1, reciprocity.2.2.2.2.2, langlandsGroup.2.2.rootNumber, artinConductor, compatibleSystems, newforms,
    (GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers).2.free.classical.newforms.atkinLehner, s_back, s_order, s_finite, s_roots⟩ s_example

import AutomorphicForms.GeneralLinear.Assembly.Theorems.RationalField
import AutomorphicForms.GeneralLinear.Assembly.Towers.DirichletMeans
import AutomorphicForms.GeneralLinear.Assembly.Towers.DegreeOnePlaces
import AutomorphicForms.GeneralLinear.Assembly.Towers.IdeleClassCharacters
import AutomorphicForms.GeneralLinear.Assembly.Towers.CuspidalSums
import AutomorphicForms.GeneralLinear.Assembly.Towers.InducedMeans
import AutomorphicForms.GeneralLinear.Assembly.Towers.DistinctTwists
import AutomorphicForms.GeneralLinear.Assembly.Towers.Averaging
import AutomorphicForms.GeneralLinear.Assembly.Towers.FundamentalUnits
import AutomorphicForms.GeneralLinear.Assembly.Towers.Family
import AutomorphicForms.GeneralLinear.Assembly.Towers.PowerSums
import AutomorphicForms.GeneralLinear.Assembly.Towers.Uniqueness
import AutomorphicForms.GeneralLinear.Assembly.Towers.GaloisConjugates
import AutomorphicForms.GeneralLinear.Assembly.Towers.Matching
import AutomorphicForms.GeneralLinear.Assembly.Towers.WeakTransfers
import AutomorphicForms.GeneralLinear.Assembly.Towers.Decomposition
import AutomorphicForms.GeneralLinear.Assembly.Towers.Adjoint
import AutomorphicForms.GeneralLinear.Assembly.Towers.AbelMeans
import AutomorphicForms.GeneralLinear.Assembly.Towers.SplitPlaces
import AutomorphicForms.GeneralLinear.Assembly.Towers.RationalRepresentations
import AutomorphicForms.GeneralLinear.Assembly.Towers.RootProducts
import AutomorphicForms.GeneralLinear.Assembly.Towers.Eigenforms
import AutomorphicForms.GeneralLinear.Assembly.Towers.GaussianField
import AutomorphicForms.GeneralLinear.Assembly.Towers.Conclusion
import AutomorphicForms.GeneralLinear.Assembly.Lifts.Automorphy
import AutomorphicForms.GeneralLinear.Assembly.Statement.NumberFieldsConclusion
import AutomorphicForms.GeneralLinear.Assembly.NumberFields.Family
import AutomorphicForms.GeneralLinear.Assembly.NumberFields.PowerSums
import AutomorphicForms.GeneralLinear.Assembly.NumberFields.Uniqueness
import AutomorphicForms.GeneralLinear.Assembly.NumberFields.Sequences
import AutomorphicForms.GeneralLinear.Assembly.NumberFields.ProjectionFormula
import AutomorphicForms.GeneralLinear.Assembly.NumberFields.Membership
import AutomorphicForms.GeneralLinear.Assembly.NumberFields.Cardinality
import AutomorphicForms.GeneralLinear.Assembly.NumberFields.Local
import AutomorphicForms.GeneralLinear.Assembly.NumberFields.Restriction
import AutomorphicForms.GeneralLinear.Assembly.NumberFields.Matching
import AutomorphicForms.GeneralLinear.Assembly.NumberFields.Conclusion

namespace GeneralLinearForms.LanglandsGroupStatements

theorem endAll : EndAll := by
  have mn := dirichletMeanRulesImplication_holds s_chr
  have dg := s_deg mn
  have wa := cuspidalSumRulesImplication_holds mn s_chr
  have im := inducedMeansImplication_holds mn dg
  have wp := distinctTwistsImplication_holds mn s_chr wa
  exact number_fields_conclusion_of_steps rationalFieldConclusion_holds mn dg s_chr wa im wp (s_avg mn) (systemUniquenessImplication_holds mn dg s_chr wa im wp (s_sep dg s_chr (s_fam s_fg)))
    (s_ring dg s_chr im (s_split s_uni mn dg s_dec.2 (s_ad s_dec.1 s_dec.2) (s_abel mn dg)) (rationalParametersImplication_holds eigenformOfFormStatement_holds (formOfEigenformImplication_holds (s_cen s_den) cuspConstantTermsVanish_holds) wa))
    s_fg s_eig towerFieldConclusionImplication_holds separatingFamilyImplication_holds separationAllFieldsImplication_holds uniquenessAllFieldsImplication_holds s_seq s_rec s_mem s_rem s_loc s_rest s_matchA s_endAll

end GeneralLinearForms.LanglandsGroupStatements

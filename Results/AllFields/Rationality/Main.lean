import GaussianModel.RankTwo.ClozelConjugation
import Results.Clauses.AutomorphicForms.IsobaricReciprocity.Main
import Results.Clauses.GaloisRepresentations.WeightMonodromy.Main
import Results.Clauses.AutomorphicForms.JointSatoTate.Main
import Results.Clauses.GaloisRepresentations.Artin.Main
import Results.AllFields.Rationality.IsobaricSums
import Results.AllFields.Rationality.LanglandsClassification
import Results.AllFields.Rationality.LanglandsSubrepresentationModels
import Results.AllFields.Rationality.RestrictedProductExistence
import Results.AllFields.Rationality.RestrictedProductConjugates
import Results.AllFields.Rationality.ComponentsAndFinitePart
import Results.AllFields.Rationality.ConverseArtinType
import Results.AllFields.Rationality.ClozelConverseAdic


namespace SectionsAndComplements.Close.RationalityOfParameters

theorem result : Result :=
  have c := Collection.Top.conjugates
  have rc := Collection.Top.reciprocity.2.2.2.1
  have every := LocalLanglandsTheory.ConjugatesUnderAutComplex.all (LocalLanglandsTheory.ConjugatesUnderAutComplex.henniart LocalLanglandsTheory.ConjugatesUnderAutComplex.psi_exists (LocalLanglandsTheory.ConjugatesUnderAutComplex.epsilon LocalLanglandsTheory.ConjugatesUnderAutComplex.integral) (LocalLanglandsTheory.ConjugatesUnderAutComplex.pairs LocalLanglandsTheory.ConjugatesUnderAutComplex.integral)) LocalLanglandsTheory.ConjugatesUnderAutComplex.induction
  have p := product
  ⟨c.1, sums every c.2.1 c.2.2 rc (choices exists_product p) p (model every c.2.1 socle),
    converseAdic MainClauses.ArithmeticGeometry.WeightMonodromyEveryPrime.result.2 MainClauses.ArithmeticGeometry.isobaricReciprocity rc, converseZero MainClauses.ArithmeticGeometry.Joint.result.1 MainClauses.ArithmeticGeometry.artin_correspondence_holds⟩

end SectionsAndComplements.Close.RationalityOfParameters

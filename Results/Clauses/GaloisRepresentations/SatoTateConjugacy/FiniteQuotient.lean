import Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Steps
import Results.Clauses.GaloisRepresentations.SatoTateConjugacy.HilbertNinetyDescent


namespace MainClauses.ArithmeticGeometry.Name

theorem s_finite : St_finite := fun _ _ _ _ γ _ _ _ ι hγ hT hH _ _ _ hι ho _ => Finite.descend γ ι hγ hT hH hι ho

end MainClauses.ArithmeticGeometry.Name

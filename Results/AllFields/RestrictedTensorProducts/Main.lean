import Results.AllFields.RestrictedTensorProducts.UniversalProperty
import Results.AllFields.RestrictedTensorProducts.FlathTheorem
import Results.AllFields.RestrictedTensorProducts.IsotypicModules
import Results.AllFields.RestrictedTensorProducts.PureVector
import Results.AllFields.RestrictedTensorProducts.MultilinearMap
import Results.AllFields.RestrictedTensorProducts.Bijectivity
import Results.AllFields.RestrictedTensorProducts.LocalGroups
import Results.AllFields.RestrictedTensorProducts.LocalOperators
import Results.AllFields.RestrictedTensorProducts.ComponentTransport
import Results.AllFields.RestrictedTensorProducts.InfinitePlace
import Results.AllFields.RestrictedTensorProducts.FinitePlace
import Results.AllFields.RestrictedTensorProducts.StandardModules
import Results.AllFields.RestrictedTensorProducts.IsomorphicFamilies
import Results.AllFields.RestrictedTensorProducts.Factorisation
import Results.AllFields.RestrictedTensorProducts.FlathUniqueness
import Results.AllFields.RestrictedTensorProducts.Hypotheses


namespace MainClauses.ArithmeticGeometry.FlathDecomposition

theorem steps : FlathHypotheses :=
  have i := inputs
  have g := asGlobal restrict generate
  have q := asQuotient localInf liftMaps
  have t := asTransport restrict
  ⟨i.1, i.2.1, i.2.2.1, i.2.2.2.1, i.2.2.2.2.1, i.2.2.2.2.2, q.2.1, q.2.2, restrict, t.1, t.2, standard, recIso, asProject isotypic localInf liftMaps g,
    asProduct dixmier isotypic (asPure density isotypic) build (asBijective density) localInf liftMaps localFin approx g,
    asDetermined localInf restrict generate g⟩

theorem result : Result := ⟨universal, fun F _ _ => ⟨Join.factorisation F steps, fun _ _ _ l => Join.uniqueness F steps l⟩⟩

end MainClauses.ArithmeticGeometry.FlathDecomposition

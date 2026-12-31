import AnabelianGeometry.ReciprocityLaw.GoodReduction.Completion
import AnabelianGeometry.ReciprocityLaw.GoodReduction.Decomposition
import AnabelianGeometry.ReciprocityLaw.GoodReduction.Homology
import AnabelianGeometry.ReciprocityLaw.GoodReduction.Composition
import AnabelianGeometry.ReciprocityLaw.GoodReduction.Kummer
import AnabelianGeometry.ReciprocityLaw.GoodReduction.WeilFunctionalEquation


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction

theorem localGoodReduction (jacobian : ClassGroupLocal) : LocalGoodReduction :=
  localGoodReduction_of kummer decompositionGroup completionResidue weilReciprocal jacobian

theorem goodReduction (jacobian : ClassGroupLocal) : Step.GoodReduction :=
  goodReduction_of (localGoodReduction jacobian)

theorem compatibleOfCurve (jacobian : ClassGroupLocal) (ramified : ClassGroupGlobal)
    (base : Step.BaseChange) : Step.CompatibleOfCurve :=
  compatibleOfCurve_of base (homologyFinitelyRamified_of kummer ramified) (goodReduction jacobian)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction

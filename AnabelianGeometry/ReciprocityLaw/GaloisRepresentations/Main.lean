import AnabelianGeometry.ReciprocityLaw.Composition
import AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Abelian
import AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.OpenSubgroupBasis
import AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Chebotarev
import AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.CompatibleLayers
import AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Density
import AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Descent
import AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Pure
import AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Subquotient
import AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Tame
import AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.WeilPolynomials


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois

private theorem finitePlaces (h : AbelianCuspForms.WeightsZeroOneIffAbelianVarieties) : AbelianCuspForms.CorrespondenceFiniteAllNumberFields :=
  fun K _ _ => (h.2 K).toCorrespondenceFinite

theorem abelianOfWeil_of_weightsZeroOneIffAbelianVarieties (h4 : IntegralRep.Main) (h14 : AbelianCuspForms.WeightsZeroOneIffAbelianVarieties) :
    Step.AbelianOfWeil :=
  abelianOfWeil h4 (abelianIffWeil h14.1) (density h4)

theorem abelianPure_of_weightsZeroOneIffAbelianVarieties (h14 : AbelianCuspForms.WeightsZeroOneIffAbelianVarieties) : Step.AbelianPure :=
  abelianPure (abelianIffWeil h14.1) tameRelation

theorem abelianCompanion_of_weightsZeroOneIffAbelianVarieties (h4 : IntegralRep.Main) (h14 : AbelianCuspForms.WeightsZeroOneIffAbelianVarieties) :
    Step.AbelianCompanion :=
  abelianCompanion (finitePlaces h14) (chebotarev h4) (density h4)

theorem galoisSteps_of_weightsZeroOneIffAbelianVarieties (h4 : IntegralRep.Main) (h14 : AbelianCuspForms.WeightsZeroOneIffAbelianVarieties) : GaloisSteps where
  density := density h4
  abelianOfWeil := abelianOfWeil_of_weightsZeroOneIffAbelianVarieties h4 h14
  abelianOfBasis := abelianOfBasis (abelianSubquotient jordanHolder)
    (abelianDescent (abelianIffWeil h14.1) (abelianSubquotient jordanHolder))
  abelianIffWeil := abelianIffWeil h14.1
  formsOfAbelian := formsOfAbelian (finitePlaces h14)
  abelianOfForms := abelianOfForms (finitePlaces h14) (chebotarev h4) (density h4)
  complex := nonempty_ringEquiv_complex
  everyPrime _ _ _ _ h p _ := ⟨h.finitelyRamified p, h.not_hasFiniteConstituent⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois

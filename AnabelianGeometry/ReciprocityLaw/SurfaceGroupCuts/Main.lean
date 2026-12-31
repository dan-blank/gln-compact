import AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Degenerate
import AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Nondegenerate
import AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.NoPeriodicPro2Element
import AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Vertices
import AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.CompatibleLayers
import AnabelianGeometry.ReciprocityLaw.Layers.BaseChange
import AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.Conditional
import AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.HodgeTateConditions
import AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.HodgeTateDeterminant


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts

theorem nodalOfDegenerate (periodic : PeriodicOfDegenerate) (balanced : Strong.BalancedOfWeightOne) :
    NodalOfDegenerate :=
  nodalOfDegenerate_of periodic (keptOfDegenerate periodic) <|
    vertexNormalizers_of rigidity periodicOfKept (periodicCyclotomic_of cuspsCyclotomic)
      Strong.conversion Strong.determinantWeight balanced

theorem finiteOrbits (weights : Step.WeightsOfCurve) (compatible : Step.CompatibleOfCurve) :
    FiniteOrbits :=
  finiteOrbits_of rigidity periodicOfKept primaryPeriodic noPeriodicOdd
    (noPeriodicTwo_of weights fun K _ _ X hX M Y V =>
      mt Strong.hasFiniteConstituent_of_hasCoinvariants
        ((compatible K X hX M).not_hasFiniteConstituent Y V)) baseChange

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts

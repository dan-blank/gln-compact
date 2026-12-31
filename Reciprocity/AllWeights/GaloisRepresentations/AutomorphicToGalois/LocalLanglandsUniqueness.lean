import Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.LocalLanglandsUniquenessStatement
import Reciprocity.RegularWeight.PadicGroups.LocalLanglands.HenniartEpsilonFactors

set_option backward.isDefEq.respectTransparency false

theorem ReciprocityAllWeights.correspondenceIsUnique : ReciprocityAllWeights.CorrespondenceIsUnique := fun x r r' h h' ι _ _ ρ good =>
  have e := (Fintype.equivFin ι).symm
  (LocalCorrespondence.SupercuspidalReciprocityUniqueness.reciprocity_reindex h e good).symm.trans
    (((LocalCorrespondence.henniart_first_aux_statement x).1 _ _ ((LocalCorrespondence.henniart_first_aux_statement x).2 r h) ((LocalCorrespondence.henniart_first_aux_statement x).2 r' h') _ (AutomorphicRepresentationsGL.reidx e ρ) (AutomorphicRepresentationsGL.Lc.good_reidx e good)).trans (LocalCorrespondence.SupercuspidalReciprocityUniqueness.reciprocity_reindex h' e good))

import Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.ConjugationInvariance
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.BaseChangeSupport
import Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.LocalExactness

namespace PolarisedDeformation
theorem ChainHypotheses.bOut (X : ChainHypotheses) (c : UnitaryBaseChange.ClozelU) (h : AutomorphicTensorProduct.HilbertNinetyBaseFields) (p : BaseChangeAndInduction.PatchI) : B.Out :=
  B.out (X.S.bSeed X.g) (X.bMain c) X.bDe B.dn B.tw X.bTy h AutomorphicTensorProduct.fl.quad X.S.up X.S.lo X.attachedProperties_of_chain X.S.baseChangeSupercuspidalSplit_holds X.galoisCompatibilityAwayFromEll₂ p
    X.S.desc X.S.bc X.S.locS X.S.wops X.S.smo X.S.glob AutomorphicTensorProduct.fl.places
end PolarisedDeformation

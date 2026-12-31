import ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.GammaData
import ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.Comparison
import ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.Statement
import ArtinConjecture.GaloisFields.LFunctions.TwistedNonvanishing.OftenGood
import ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GlobalStatements
import ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.SatakeShape
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.PAN

def GoodEnlargeN : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.TwistedNonvanishingTowers₂.GoodEnlarge'
def TowerEstimatesOfParts : Prop := ArtinGalois.PW.PlAx → ArtinGalois.PW.CompactGroupMomentBounds → ArtinGalois.PW.A4true → ArtinGalois.PW.PrimeRankSupercuspidalTowerBound → ArtinGalois.PW.G1true → ArtinGalois.PW.OftenTrue →
  ArtinGalois.PW.PrimeRankTowerEstimates
def MemShapeN : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.PW.MemShape
def AbstractEstimatesOfTower : Prop := ArtinGalois.PW.PrimeRankTowerEstimates → ArtinGalois.PW.Export
end ArtinGalois.PAN

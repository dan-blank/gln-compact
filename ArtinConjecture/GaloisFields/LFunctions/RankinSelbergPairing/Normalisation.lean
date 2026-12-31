import ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.TransferShift
import ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.InverseRootBound
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.PW
def NormalisationBoundsOfRankinSelberg : Prop := ArtinGalois.Pair.LuoRudnickSarnakExponentBound → ArtinGalois.Pair.Orth → ArtinGalois.Pair.Adj → ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound → ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → ArtinGalois.AutomorphicAnalyticInputs.Tree →
  MSd → BrN
end ArtinGalois.PW

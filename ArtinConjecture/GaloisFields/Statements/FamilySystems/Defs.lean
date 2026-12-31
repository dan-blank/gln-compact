import ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.SpectralTheorem
import ArtinConjecture.GaloisFields.Statements.CuspForms.RankinSelbergHypotheses
set_option autoImplicit false
namespace ArtinGalois.BaseChangeLemmaOfInputs
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
abbrev In : Prop := ArtinGalois.CuspFormRankinSelbergHypotheses.All
abbrev Cmp : Prop := ArtinGalois.LocalGlobalCompatibilityInputs.Comp
def InAll : Prop := In
def StrongMultiplicityOneOfInputs : Prop := In → StrongMultiplicityOne₆
def RamanujanSupercuspidalOfLLC : Prop := In → LocalCorrespondence.LLC → Cmp → ConductorInfCharCompat → CaraianiRamanujanSupercuspidal
def NSatake : Prop := SatakeG
def FixedFormExponentBoundReduction : Prop := Tree → MuellerSpehFixedFormBound
def HTReduction : Prop := Tree → EulerFactorUniformBound → HarcosThornerConvexityBound
def BrumleyThornerZamanReduction : Prop := Tree → EulerFactorUniformBound → HarcosThornerConvexityBound → BrumleyThornerZaman
def NSieve : Prop := In → SatakeG → Sieve
def NSpecThm : Prop := SpecThm
def WhittakerSobolevClaim : Prop := WhittakerSobolevInequality
end ArtinGalois.BaseChangeLemmaOfInputs

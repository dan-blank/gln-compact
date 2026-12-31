import ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.UniformExponentBound
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.PW
def FirstPartOfContinuation : Prop := ContinuationAndSummability → LogDerivLemmaFirstPart
def BrumleyBoundOfContinuation : Prop := ContinuationAndSummability → BrumleyBoundImaginaryAxis
end ArtinGalois.PW

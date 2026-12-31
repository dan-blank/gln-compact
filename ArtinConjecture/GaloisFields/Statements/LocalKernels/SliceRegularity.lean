import ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalAveraging
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces

section glob
variable {k : Fld} [NumberField k] [IsCMField k]

def PlacesAbove₄ (g : GlobalChoices k) (v : (places k).V) : Finset (RamanujanSelberg.Pl k) :=
  if h : (places k).split v then {(g.Qs v h).w, conjOf (g.Qs v h).w} else {(g.Qi v h).w}

end glob

end ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity

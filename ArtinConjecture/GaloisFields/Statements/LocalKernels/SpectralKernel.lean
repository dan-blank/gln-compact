import ArtinConjecture.GaloisFields.Statements.LocalKernels.MirabolicSubgroup
import ArtinConjecture.GaloisFields.Statements.LocalKernels.SliceLocalFactor
import ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.WhittakerDensities
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.DensityOnCountableFamily
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound

def HaarPEx : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (P0 : Subgroup (x.G n)), IsCompact (P0 : Set (x.G n)) → ∃ μ0, IsHaarProbabilityOnSubgroup P0 μ0
end ArtinGalois.AutomorphicHeckeAnalysis.DensityOnCountableFamily

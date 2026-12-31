import ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.Defs
import ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.Defs
import Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSoluble.X.A12.Per
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding
open ArtinSoluble.X.A12.Norm (above)
variable {k : Fld} [NumberField k] [IsCMField k]

def below (Sg : Finset (places k).V) : Finset (RamanujanSelberg.Pl (maximalRealSubfield k)) := Sg.image fun v => v.1.under (𝓞 (maximalRealSubfield k))

end ArtinSoluble.X.A12.Per

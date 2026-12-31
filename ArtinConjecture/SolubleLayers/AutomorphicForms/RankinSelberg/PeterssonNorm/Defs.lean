import ArtinConjecture.GaloisFields.Statements.MassFormula.GlobalUnfolding
import Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
open NumberField
open scoped Classical
noncomputable section
namespace ArtinSoluble.X.A12.Norm
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding

def above {k : Fld} [NumberField k] [IsCMField k] (Sg : Finset (places k).V) : Finset (RamanujanSelberg.Pl k) := Sg.biUnion fun v => {v.1, conjOf v.1}

theorem notMem_above {k : Fld} [NumberField k] [IsCMField k] {Sg : Finset (places k).V} {w} :
    w ∉ above Sg ↔ ∀ v ∈ Sg, w ≠ v.1 ∧ w ≠ conjOf v.1 := by
  simp only [above, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, not_exists, not_and, not_or]

end ArtinSoluble.X.A12.Norm

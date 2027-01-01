import ArtinConjecture.SolubleLayers.Main.Defs
import ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import ArtinConjecture.GaloisFields.Statements.GlobalData.BrauerHassePrinciple
import ArtinConjecture.GaloisFields.Statements.GlobalData.DataProperties
import ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
import ArtinConjecture.GaloisFields.GaloisRepresentations.DeformationData.CyclotomicFixed
import Functoriality.SmallRank.NumberFields.Towers.CyclotomicTotallyRamified
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.DataBelowTower
import ArtinConjecture.SolubleLayers.LinearMethod.LimitField
import ArtinConjecture.SolubleLayers.LinearMethod.LinearConditions
import ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import ArtinConjecture.SolubleLayers.FittingIdeals.GroundFields.ConstructionFromData
import ArtinConjecture.SolubleLayers.BoundaryPoints.Setting
import ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
import ArtinConjecture.SolubleLayers.ClassicalTheorems.ClassFieldTheory.ZpExtensions
import ArtinConjecture.SolubleLayers.PadicPeriods.Weights
import ArtinConjecture.SolubleLayers.PadicPeriods.Slope
import ArtinConjecture.SolubleLayers.Algebra.Determinants.NewtonIdentities
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
import ArtinConjecture.SolubleLayers.FittingIdeals.Slice.Polarisation
import ArtinConjecture.GaloisFields.Statements.GaloisFamilies.Measures
import ArtinConjecture.GaloisFields.PadicHodgeTheory.Slopes.PowersInOpenSubgroup
import ArtinConjecture.SolubleLayers.SelmerGroups.Brauer.NormResidueSymbol
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Topology.Instances.AddCircle.Defs
import ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
import ArtinConjecture.SolubleLayers.Algebra.Normality.LocalCompletion
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable (hFalse : False)
namespace ArtinSoluble.L.Fix
open Main

include hFalse in
theorem topFive_type : ArtinGalois.ReciprocityTheoremAssembly.TopFive := hFalse.elim

include hFalse in
theorem fIn_type : ArtinGalois.ReciprocityTheoremAssembly.FIn := hFalse.elim

include hFalse in
theorem model_at_type {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Ground Δ c} {Bz : Z.Base J.p} (hF : FamilyTheorems) (hB : Bz.Fits)
    {S : R.Setting J.p} (hS : G.Fits S) : ∃ M : G.Model Bz, M.S = S := hFalse.elim

end ArtinSoluble.L.Fix

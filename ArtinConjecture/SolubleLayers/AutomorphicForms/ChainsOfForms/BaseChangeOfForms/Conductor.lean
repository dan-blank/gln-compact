import ArtinConjecture.SolubleLayers.AutomorphicForms.ConductorBounds.ConductorGammaDecay
import ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.SumOfCharacters
import ArtinConjecture.GaloisFields.AutomorphicForms.FiniteComponents.Main
import ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
import ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LocalComponents
import ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.ConductorEpsilon
import ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LevelConductor
import ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.ArtinConductor
import ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.CollectedStatements
import ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
import ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import ArtinConjecture.GaloisFields.Assembly.MainTheorems.AlgebraicClosurePlaces
noncomputable section
namespace ArtinSoluble.X.ZV.Fm
open NumberField IsDedekindDomain Filter ArtinGalois.Fam
open DworkFamily.St (Fld)
open LocalCorrespondence (lf WD)
open ArtinGalois.AutomorphicAnalyticInputs (weilDeligneArtinConductor)
open ArtinGalois.Aut (Loc HasFiniteLocalParameter)
variable {K C : Fld} [NumberField K] [NumberField C] {n : ℕ} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} {φ : RamanujanSelberg.G K n → ℂ}

theorem compF : ArtinGalois.AutomorphicAnalyticInputs.LocalComponentsExistUnique₂ := by
  obtain ⟨l, l₂, -⟩ := ArtinGalois.EJ.jLent_holds
  exact A12.CompF.main A12.InAll_holds.loc.llc l (ArtinGalois.ComparisonReductions.finitePlaceComparisonOfLocalGlobal_holds l₂ l)

variable (L : LocalCorrespondence.IsLocalLanglandsData a ε r) (hn : 0 < n)
include L hn

variable (cp : ArtinGalois.LocalGlobalCompatibilityInputs.Comp)
include cp

end ArtinSoluble.X.ZV.Fm

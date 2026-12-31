import ArtinConjecture.GaloisFields.Statements.Germs.LatticeBound
open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG ArtinGalois.InertiaProjectorUpToConjugation ArtinGalois.JetResidueLattice
open ArtinSoluble.Main (Data MiddleAt FamilyTheorems Ground Cond Middle)
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.ContinuousJetModels

def ContinuousJetLiftExists : Prop := ∀ (U : At) (V : GermData U), Jets U V fun A _ _ _ π =>
  ∃ ρ, IsRhoOf U V π ρ ∧ ArtinGalois.BNodes33.IsContinuousIntegralSeedLift U.S A U.Q U.r₀ (fun i => π ((GermOf U V).δ i)) ρ

def IntegralRepOfContinuousLattice : Prop := ImpAt_ex → JetProjectorUpToConjugation → ImpAt_latticec → ContinuousJetLiftExists

end ArtinGalois.ContinuousJetModels

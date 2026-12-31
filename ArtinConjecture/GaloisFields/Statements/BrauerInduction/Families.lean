import ArtinConjecture.GaloisFields.Families.LocalParameters.GammaFactors
import ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.PowerSums
import ArtinConjecture.GaloisFields.AutomorphicForms.Towers.Defs
import ArtinConjecture.GaloisFields.Statements.BrauerInduction.Basic
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.BrauerParameterFamilies
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf)

def Layers (F L : DworkFamily.St.Fld) [NumberField F] [NumberField L] (A : RamanujanSelberg.RealIsobaricSum F) : Prop :=
  ∀ (M : DworkFamily.St.Fld) [NumberField M] (hM : F ≤ M), ArtinGalois.FieldTowers.ALayer F L M →
    ∃ SM : RamanujanSelberg.RealIsobaricSum M, IsSum SM ∧ letI := ArtinGalois.alg hM; EqAtAlmostAllPlaces (isobaricSumDatum SM) (res M (isobaricSumDatum A))

def UnrIn (F L : DworkFamily.St.Fld) [NumberField F] [NumberField L] (h : F ≤ L) (u : RamanujanSelberg.Pl F) : Prop :=
  letI := ArtinGalois.alg h; ∀ P : RamanujanSelberg.Pl L, P.asIdeal.under (𝓞 F) = u.asIdeal → P.asIdeal.ramificationIdx (𝓞 F) = 1

def SumParameterFiniteComponent : Prop := AllL fun _ _ r => AllF fun F _ _ => ∀ (S : RamanujanSelberg.RealIsobaricSum F) (φ : Fam F), (∀ i, Sph (S.f i).φ) →
  OfSum r S φ → ∀ v, IsobaricHasFiniteParameter r v S (φ.fin v) ∧ ∀ (m : ℕ) (V : LocalCorrespondence.WD (lf v) m), IsobaricHasFiniteParameter r v S V →
    ∃ h : φ.n = m, (h ▸ φ.fin v : LocalCorrespondence.WD (lf v) m).Iso V

def SumParameterComponentOfInputs : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → SumParameterFiniteComponent
end ArtinGalois.BrauerParameterFamilies

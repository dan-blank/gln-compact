import ArtinConjecture.GaloisFields.Statements.ConverseTheorem.FamilyCount
import ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.SatakeShape
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def Match (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (Tw : Tower2 k) (n : ℕ) (i : ArtinGalois.PW.Fam Tw)
    (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) : Prop := let W := W0 T Tw n gc
  π.out.1.n = W.N ∧ ∀ p, pl p ∉ W.S → W.dat π p = W.tracePowerAtPrime i p (W.ev i τ).2 / (Real.sqrt (deg p * nm p) : ℂ)

end ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses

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

def Lift : Prop := ArtinGalois.PW.MemShape → In → Tree → SatakeG → LocalWhittakerBounds → TensorConductorInequality → EllipticParameterPrimeRank → FamCount → AsaiContinuation →
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (n : ℕ) (Tw : Tower2 k), 1 ≤ n → Tw.N = 2 * n + 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ i τ, ∃ π : Form k, Match T gc Tw n i τ π ∧ ArtinGalois.AutomorphicAnalyticInputs.cond π.out.1 ≤ C * (W0 T Tw n gc).X i

end ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses

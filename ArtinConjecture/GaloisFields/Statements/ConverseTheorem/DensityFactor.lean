import ArtinConjecture.GaloisFields.Statements.Slices.UniformOrderCentralCharacter
import ArtinConjecture.GaloisFields.Statements.RelativeTraceFormula.WeylIntegration
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

def E7 {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (R : ℕ) (M : ℝ)
    (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) {r : ℕ} (c : Cf (base T) r) (t : Fin c.1 → ℝ) : ℂ :=
  (∏ a, eps Tw i (c.2.1 a) (line M t a)) * ContinuedMean (W0 T Tw n gc) (th R) i (mon T Tw n gc i μ) c.2.1 (line M t)


section hyb
variable {k : Fld} [NumberField k] [IsCMField k]
structure FreeLocalData (g : GlobalChoices k) (n : ℕ) where
  Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ
  Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ
variable {g : GlobalChoices k} {n : ℕ}
def FreeLocalData.Φ (D : FreeLocalData g n) (s : RamanujanSelberg.G k (2 * n + 1)) : ℂ := ∏ᶠ v, if h : (places k).split v then D.Φs v h (cpt (g.Qs v h).w s).val
  else D.Φi v h (cpt (g.Qi v h).w s).val
def FreeLocalData.mix (P : Finset (places k).V) (D D' : FreeLocalData g n) : FreeLocalData g n :=
  ⟨fun v h => if v ∈ P then D.Φs v h else D'.Φs v h, fun v h => if v ∈ P then D.Φi v h else D'.Φi v h⟩
end hyb

section conc
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def IsConjugateTransport {w w' : RamanujanSelberg.Pl k} {r : ℕ} (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf w') r) (σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r) : Prop :=
  ∃ (e : (LocalCorrespondence.lf w').K ≃+* (LocalCorrespondence.lf w).K) (Tr : σb.V ≃ₗ[ℂ] σ₂.V), Continuous e ∧
    (∀ a : k, e (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a)) ∧
    ∀ (x : (LocalCorrespondence.lf w').G r) y, Tr (σb.π x y) = σ₂.π (Matrix.GeneralLinearGroup.map e.toRingHom x) (Tr y)

variable {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {n : ℕ} {O : ℝ} {κ : ℕ} {Tw : Tower2 k}
end conc

def TrEx : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (w : RamanujanSelberg.Pl k) (r : ℕ) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf w)) r),
  ∃ σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r, IsConjugateTransport σb σ₂ ∧ (σb.Generic → σ₂.Generic) ∧ (HasExponentsBelowHalf σb → HasExponentsBelowHalf σ₂) ∧
    ∀ σ₂' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r, IsConjugateTransport σb σ₂' → ∀ (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (m : ℕ) (τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) m) (s : ℂ),
      rankinSelbergGamma D τ σ₂ s = rankinSelbergGamma D τ σ₂' s

end ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData

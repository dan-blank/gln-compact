import ArtinConjecture.GaloisFields.Statements.MassFormula.MassChain
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodIntegral₂
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

section lev
variable {x : LocalCorrespondence.LF}
def cm (x : LocalCorrespondence.LF) (m : ℕ) : ℝ := (x.q : ℝ) ^ (-(m : ℤ))

def lastRowCongruenceIndicator (x : LocalCorrespondence.LF) {r : ℕ} (m : ℕ) (v : Fin (r + 1) → x.K) : ℂ :=
  if ∀ i, ‖v i - (Pi.single (Fin.last r) (1 : x.K) : Fin (r + 1) → x.K) i‖ ≤ cm x m then 1 else 0
end lev

section loc
variable {k : Fld} [NumberField k] [IsCMField k]

def flickerLocalIntegralAtOne (g : GlobalChoices k) {n : ℕ} (v : (places k).V) (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ)
    (m : ℕ) : ℂ :=
  if h : (places k).split v then (g.Qs v h).flickerIntegral (Wf (g.Qs v h).w) (ConjugateWhittakerFunction (g.Qs v h).w Wf) (lastRowCongruenceIndicator (g.Qs v h).y m) 1
  else (g.Qi v h).flickerIntegral (Wf (g.Qi v h).w) (lastRowCongruenceIndicator (g.Qi v h).y m) 1

end loc

def MemberLocalComponentsExist : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) (v : (places k).V),
    (∀ h : (places k).split v, ∃ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)),
      IsFormOfMember τ φ ∧ ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁ ∧ σ₁.IsDual σ₂) ∧
    (∀ h : ¬ (places k).split v, ∃ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)),
      IsFormOfMember τ φ ∧ ArtinGalois.Aut.Loc (g.Qi v h).w φ σ)

end ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodIntegral₂

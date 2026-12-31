import ArtinConjecture.GaloisFields.Statements.TestFunctions.StandardLocalDatum
import ArtinConjecture.GaloisFields.Statements.AdelicMeasures.AdelicFubini
import ArtinConjecture.GaloisFields.Statements.SpectralMembers.FinitenessOverCMFields
import ArtinConjecture.GaloisFields.Statements.ThetaSystems.ArchimedeanRegularity
import ArtinConjecture.GaloisFields.Statements.MassFormula.VanishingComponents
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Mz
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9

section defs
variable {k : Fld} [NumberField k] [IsCMField k]

abbrev ArF (k : Fld) [NumberField k] (N : ℕ) : Type := (InfinitePlace k → Matrix (Fin N) (Fin N) ℂ) → ℂ

def IsVectorOfMember {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} (τ : ArtinGalois.PW.Mem Tw i) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) : Prop :=
  ∃ f : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsFormOfMember τ f ∧ φ ∈ ArtinGalois.Aut.SatakeSpan f

def IsKFiniteUnramifiedOff {N : ℕ} (E₀ : Finset (places k).V) (φ : RamanujanSelberg.G k N → ℂ) : Prop :=
  IsArchimedeanKFinite φ ∧
  (∀ w : RamanujanSelberg.Pl k, (∀ v ∈ E₀, w ≠ v.1 ∧ w ≠ conjOf v.1) → ∀ x ∈ RamanujanSelberg.KO w N, ∀ y, φ (y * RamanujanSelberg.finitePlaceEmbedding w x) = φ y) ∧
  ∀ v ∈ E₀, ∀ w ∈ ({v.1, conjOf v.1} : Finset (RamanujanSelberg.Pl k)), ∃ U : Subgroup (GL (Fin N) (w.adicCompletion k)),
    IsOpen (U : Set (GL (Fin N) (w.adicCompletion k))) ∧ ∀ x ∈ U, ∀ y, φ (y * RamanujanSelberg.finitePlaceEmbedding w x) = φ y

def WhittakerFactorsOverFinitePlaces (g : GlobalChoices k) {N : ℕ} (φ : RamanujanSelberg.G k N → ℂ) (Wi : ArF k N)
    (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k) → ℂ) : Prop :=
  ∀ x, (g.Z N).WhittakerCoefficientAt φ x = Wi (fun w => cI w x) * ∏ᶠ w : RamanujanSelberg.Pl k, Wf w (cpt w x)

def InMod (g : GlobalChoices k) {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} (E₀ : Finset (places k).V) (τ : ArtinGalois.PW.Mem Tw i)
    (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ) : Prop :=
  SphOff E₀ Wf ∧ ∀ v ∈ E₀,
    (∀ (h : (places k).split v) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)), IsFormOfMember τ φ →
      ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁ → σ₁.IsDual σ₂ → Wf (g.Qs v h).w ∈ σ₁.Wh (g.Qs v h).D.ψ ∧
      ConjugateWhittakerFunction (g.Qs v h).w Wf ∈ σ₂.Wh (g.Qs v h).D.ψ⁻¹) ∧
    (∀ (h : ¬ (places k).split v) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)), IsFormOfMember τ φ →
      ArtinGalois.Aut.Loc (g.Qi v h).w φ σ → Wf (g.Qi v h).w ∈ σ.Wh (g.Qi v h).Dx.ψ)

def TrK {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} (τ : ArtinGalois.PW.Mem Tw i) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) : Prop :=
  ∃ (φ₀ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (y : RamanujanSelberg.G k (2 * n + 1)), IsVectorOfMember τ φ₀ ∧ IsArchimedeanKFinite φ₀ ∧ φ = fun x => φ₀ (x * y)

def localKirillovProductSameMeasure (g : GlobalChoices k) {n : ℕ} (v : (places k).V)
    (Wf Wf' : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ) : ℂ :=
  if h : (places k).split v then kirD (g.Qs v h).D (Wf (g.Qs v h).w) (Wf' (g.Qs v h).w) *
    kirD (g.Qs v h).D (ConjugateWhittakerFunction (g.Qs v h).w Wf) (ConjugateWhittakerFunction (g.Qs v h).w Wf')
  else (g.Qi v h).kirillovProduct₂ (Wf (g.Qi v h).w) (Wf' (g.Qi v h).w)
end defs

def HeckeOrth2 : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ i (τ τ' : ArtinGalois.PW.Mem Tw i) (ψ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ), τ' ≠ τ → IsVectorOfMember τ' ψ → IsVectorOfMember τ φ → peterssonProduct g ψ φ = 0

def EventualUnfoldingIdentity : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ d : UnfoldingMeasureData g (2 * n + 1), d.IsAdmissibleMeasureData ∧ ∃ c : ℂ, ∃ κ₀ : ℕ,
  ∀ κ ≥ κ₀, ∀ (Tw : Tower2 k), Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) i (τ : ArtinGalois.PW.Mem Tw i)
    (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ), IsVectorOfMember τ φ → peterssonProduct g (g.θ (S.Φ i 0)) φ = c * unfoldedIntegral d (S.Φ i 0) φ

def MassChainOrthogonality : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ (S : Sys T Tw n gc g κ O) i (ψ : ArtinGalois.PW.Mem Tw i → RamanujanSelberg.G k (2 * n + 1) → ℂ), (∀ τ, IsVectorOfMember τ (ψ τ)) →
    (∀ x, g.θ (S.Φ i 0) x = ∑ᶠ τ, ψ τ x) → ∀ τ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ), IsVectorOfMember τ φ →
      peterssonProduct g (ψ τ) φ = peterssonProduct g (g.θ (S.Φ i 0)) φ

section bs
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def BPart2 {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} (g : GlobalChoices k) (i : ArtinGalois.PW.Fam Tw)
    (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ) (B : ℝ) : Prop :=
  ∃ b : (W0 T Tw n gc).S → ℝ, (∀ v : (W0 T Tw n gc).S, ∃ (h : (places k).split v.1) (E : SplitWhittakerFamily (g.Qs v.1 h) (2 * n) (Φs v.1 h))
      (o : E.Ω), Φs v.1 h = (g.Qs v.1 h).SplitTestFunctionOfWhittaker (E.W₁ o) (E.W₂ o) ∧ (g.Qs v.1 h).Bv (Φs v.1 h) (E.τ₁ o) (E.τ₂ o) (b v) ∧
      (E.τ₁ o).IsDual (E.τ₂ o) ∧ ∀ t ∈ i.2.1, ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) hφ,
        Tw.Member i.1 t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ → ArtinGalois.Aut.Loc (g.Qs v.1 h).w φ (E.τ₁ o)) ∧
    B = ∏ v : (W0 T Tw n gc).S, b v

def IsTiedLocalFactorProduct {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ}
    (S : Sys T Tw n gc g κ O) (i : ArtinGalois.PW.Fam Tw) (B : ℝ) : Prop :=
  ∃ (f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ)
    (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
    (Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ),
    LocData S i f Φs Φi ∧ BPart2 (T := T) (gc := gc) g i Φs B
end bs

def TiedLocalFactorProductBound : Prop := SchurS → ArtinGalois.PW.MemShape → ArtinGalois.SliceCentralCharacter.SpectralSideExpansion → ArtinGalois.BaseChangeIntermediate.NearPar → In → Tree → SatakeG → LocalWhittakerBounds₂ → TensorConductorInequality → EllipticParameterPrimeRank →
  FamCount → AsaiContinuation →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ S : Sys T Tw n gc g κ O, let W := W0 T Tw n gc
      (∀ i, ∃ B, IsTiedLocalFactorProduct S i B) ∧ ∃ C : ℝ, 0 < C ∧ ∀ i B, IsTiedLocalFactorProduct S i B →
        C⁻¹ * W.T i ^ (-(W.N * (W.N - 1) / 4 : ℝ)) ≤ B ∧ B ≤ C * W.T i ^ (-(W.N * (W.N - 1) / 4 : ℝ))

def XBv : Prop := ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeLemmaOfInputs.SupercuspidalFinitenessUniform → ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → TiedLocalFactorProductBound
def MassChainVolumeHeckeOrthogonality : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → FinVol ∧ HeckeOrth2
end ArtinGalois.AutomorphicHeckeAnalysis.Mz

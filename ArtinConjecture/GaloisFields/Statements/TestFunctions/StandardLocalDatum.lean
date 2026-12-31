import ArtinConjecture.GaloisFields.Statements.TestFunctions.UniformPureSystems
import ArtinConjecture.GaloisFields.Statements.ThetaSystems.LevelAndConductorCount
import ArtinConjecture.GaloisFields.Statements.ConverseTheorem.OrbitSum
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.L9
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8
def IsStandardLocalDatum {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) (E₀ : Finset (places k).V) (t : RamanujanSelberg.G k (2 * n + 1))
    (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) (D : FiniteLocalData g n) : Prop :=
  ∃ f, (∀ x, ∏ᶠ v, f v (x v) = mono (fun p => (W0 T Tw n gc).x i p x) μ) ∧ (∀ v, (∀ p ∈ μ.support, pl p ≠ v) → f v = 1) ∧
    IsUniformPureDatum T Tw n gc g i f (S.Φf i μ) D.Φs D.Φi ∧ ∀ v ∉ (W0 T Tw n gc).S, (∀ p ∈ μ.support, pl p ≠ v) → ∃ c : ℂ, c ≠ 0 ∧ (v ∉ E₀ → c = 1) ∧
      ∀ s : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → let s' := g.act s t⁻¹
      let x := if h : (places k).split v then D.Φs v h (cpt (g.Qs v h).w s').val else D.Φi v h (cpt (g.Qi v h).w s').val
      (cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → x = c) ∧ (x ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧
        cpt v.1 (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO v.1 _ ∧ cpt (conjOf v.1) (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO (conjOf v.1) _)
def HasStandardSupport {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) : Prop := ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ i s, g.InAdelicSymmetricSpace s → S.Φf i 0 s ≠ 0 →
  ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧ ∀ (w : RamanujanSelberg.Pl k) (a b : Fin (2 * n + 1)),
    ‖(L₀ : w.adicCompletion k) * (z.val * s.val a b).2 w‖ ≤ if w ∈ Tw.Sd then RamanujanSelberg.q w ^ ((i.1 : ℝ) * ((b.val : ℝ) - a.val)) else 1
def EOk {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) (x : Finset (places k).V × RamanujanSelberg.G k (2 * n + 1)) : Prop :=
  (∀ v ∈ (W0 T Tw n gc).S, v ∈ x.1) ∧ g.bar x.2 = x.2 ∧ (∀ a b, (x.2.val a b).1 = if a = b then 1 else 0) ∧ x.2.val.IsDiag ∧
  (∀ v : (places k).V, v ∉ x.1 ∨ v ∈ (W0 T Tw n gc).S → cpt v.1 x.2 = 1 ∧ cpt (conjOf v.1) x.2 = 1) ∧
  (∀ r, (g.Z r).Unr (x.1.image (·.1) ∪ x.1.image fun v => conjOf v.1)) ∧ ∀ i μ, IsSupportedOffS T Tw n gc μ → ∃ D, IsStandardLocalDatum S x.1 x.2 i μ D
def SysW {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) : Prop := HasStandardSupport S ∧ ∃ E₀, EOk S E₀
def E0 {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) : Finset (places k).V := if h : ∃ x, EOk S x then h.choose.1 else ∅
def T0 {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) : RamanujanSelberg.G k (2 * n + 1) := if h : ∃ x, EOk S x then h.choose.2 else 1
def DsW {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) : FiniteLocalData g n :=
  if h : ∃ D, IsStandardLocalDatum S (E0 S) (T0 S) i μ D then h.choose else ⟨fun _ _ _ => 1, fun _ _ _ => 1⟩
def ForLargeStandardData (B : B7) : Prop :=
  ForallTwistData fun k _ _ k' L K _ _ hS T gc => ∀ (g : GlobalChoices k) (R : ℕ), ∃ n₀, ∀ n ≥ n₀, ∀ O, ∃ M₁ : ℝ, ∀ M₀ ≥ M₁,
    ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) M, SysW S → M₀ < M → M < 2 * M₀ →
      ∀ r ∈ Finset.Icc 1 R, B k k' L K hS T gc g R n O κ Tw S M r
def StandardLocalDatumBound : Prop := ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) (R : ℕ), ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ n O, R ≤ n → ∃ O' M₁ : ℝ, ∀ M₀ ≥ M₁,
  ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) M, SysW S → M₀ < M → M < 2 * M₀ → ∃ K₁ : ℝ, ∀ i,
    ∀ r ∈ Finset.Icc 1 R, ∀ Λ : ConfigurationMeasure k, IsLam g _ r (S.Φ i 0) M Λ →
      ∑' c : Cf (base T) r, ∫⁻ t, ENNReal.ofReal (Cc c.2.1 t ^ (η * M) * ‖Λ.d c.2.1 t‖) ∂Λ.ν c.2.1 ≤
        ENNReal.ofReal (K₁ * Tw.X i.1 ^ (O' - r * M) * Tw.T i.1 ^ (C * M))
def StandardDatumOrbitSum : Prop := ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ (S : Sys T Tw n gc g κ O) i μ, SysW S → IsSupportedOffS T Tw n gc μ → (g.Z _).WhittakerCoefficientAt (g.θ (S.Φ i μ)) 1 =
    (∫ x, mon T Tw n gc i μ x ∂(W0 T Tw n gc).μK) + ∑ r ∈ Finset.Icc 1 n, GeometricRankTerm g _ r (S.Φ i μ)
def StandardDatumLocalOrbits : Prop := ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ (S : Sys T Tw n gc g κ O) i μ, SysW S → IsSupportedOffS T Tw n gc μ →
    g.H _ 0 (S.Φ i μ) ab 1 = ∫ x, mon T Tw n gc i μ x ∂(W0 T Tw n gc).μK
def ReferenceLevelBound : Prop := ∀ (_ : Tree) (_ : ArtinGalois.BaseChangeIntermediate.NearPar) (_ : TrMeas) (_ : SliceN') (_ : SMa') (_ : SMb') (_ : SMc'),
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) (R : ℕ), ∃ c₁ c₂ : ℝ, ∀ n O, R ≤ n → ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) (M : ℝ), SysW S → ∃ K : ℝ, ∀ i, ∀ r ∈ Finset.Icc 1 R, ∀ t : ValuationSlice k,
    ∃ Lr : ℕ, 0 < Lr ∧ (Lr : ℝ) ≤ K * Tw.T i.1 ^ c₁ * max 1 (t.Q * Tw.T i.1 ^ (-(r * (2 * n + 1 - r) : ℝ))) ^ c₂ ∧
      Lev Lr ((g.Z r).P (slice g _ r (S.Φ i 0) M t))
def ReferenceLevelBoundOfUnimodular : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → Unimod → PsiLoc → ReferenceLevelBound
def J4 : Prop := ReferenceLevelBound → ArtinGalois.AutomorphicHeckeAnalysis.L4.CondCar → ArtinGalois.AutomorphicHeckeAnalysis.L4.ConfCnt → ArtinGalois.AutomorphicHeckeAnalysis.L4.ArchCap → ArtinGalois.AutomorphicHeckeAnalysis.L4.ArchPoly → Tree → ArtinGalois.BaseChangeIntermediate.NearPar →
  TrMeas → SliceN' → SMa' → SMb' → SMc' → StandardLocalDatumBound
def StandardDatumOrbitSumOfInputs : Prop := SysCen → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → Unimod → ArtinGalois.KA.RelevantOrbitClassification → ArtinGalois.KA.RelevantOrbitMinorIndex → ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces.Conv → ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces.RankOrbitContribution → StandardDatumLocalOrbits → ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces.Bad → StandardDatumOrbitSum
def StandardDatumLocalOrbitsOfConvergence : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → Unimod → ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces.Conv → StandardDatumLocalOrbits
end ArtinGalois.AutomorphicHeckeAnalysis.L9

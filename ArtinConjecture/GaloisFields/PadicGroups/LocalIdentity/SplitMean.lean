import ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertMean
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def IsUniformSplitFamily {G : Glob F k} {Q : QS G} {m : ℕ} {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ} (E : SplitWhittakerFamily Q m Φ) : Prop :=
  (GaugeW Q.D E.W₁ ∧ GaugeW Q.D E.W₂) ∨ Subsingleton E.Ω
def SplitDualZetaIntegral {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) (n r : ℕ) (W : x.G n → x.G n → ℂ) (W₁ W₂ : x.G r → ℂ) (s : ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ D fun a₁ : x.G r => LocalCorrespondence.iwasawaIntegral₂ D fun a₂ : x.G r =>
    LocalCorrespondence.ev (fun g₁ => LocalCorrespondence.ev (fun g₂ => W g₁ g₂) (blockShiftPermMatrix n r * upperLeftBlockEmbed n a₂.val)) (blockShiftPermMatrix n r * upperLeftBlockEmbed n a₁.val) * W₁ a₁ * W₂ a₂ *
      ((‖a₁.val.det‖ * ‖a₂.val.det‖ : ℝ) : ℂ) ^ (s + ((n : ℂ) - r - 1) / 2)
def splitWhittakerAverage {x : LocalCorrespondence.LF} (D Dm : LocalCorrespondence.Ms x) (n r' L : ℕ) (lv : ℕ → ℕ) (W : x.G n → x.G n → ℂ) (g₁ g₂ : x.G n) : ℂ :=
  iteratedColumnAverage D n (r' + 1) lv (twistedColumnAverage D n r' L (fun h₁ => iteratedColumnAverage Dm n (r' + 1) lv (twistedColumnAverage Dm n r' L (fun h₂ => W h₁ h₂)) g₂)) g₁

def SplitZetaMeanExchange : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n r' : ℕ), 2 * (r' + 1) < n →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ → ∀ (V₁ V₂ : Ω → x.G n → ℂ) (f : Ω → ℂ),
  Measurable f → (∃ B : ℝ, ∀ o, ‖f o‖ ≤ B) → GaugeW D V₁ → GaugeW D V₂ → LevelW V₁ → LevelW V₂ →
  (∀ g₁ g₂, Measurable fun o => V₁ o g₁ * V₂ o g₂) →
  ∀ W₁ W₂ : x.G (r' + 1) → ℂ, GaugeW D (fun _ : Unit => W₁) → LevelW (fun _ : Unit => W₁) →
    GaugeW D (fun _ : Unit => W₂) → LevelW (fun _ : Unit => W₂) →
  ∃ C₀ : ℝ, ∀ s : ℂ, s.re < C₀ →
    (∀ o, DifferentiableAt ℂ (DualZetaIntegral D n (r' + 1) (V₁ o) W₁) s ∧ DifferentiableAt ℂ (DualZetaIntegral D n (r' + 1) (V₂ o) W₂) s) ∧
    SplitDualZetaIntegral D n (r' + 1) (fun g₁ g₂ => ∫ o, f o * V₁ o g₁ * V₂ o g₂ ∂μ) W₁ W₂ s =
      ∫ o, f o * (DualZetaIntegral D n (r' + 1) (V₁ o) W₁ s * DualZetaIntegral D n (r' + 1) (V₂ o) W₂ s) ∂μ
def GammaIndependentOfMeasureDatum : Prop := ∀ (x : LocalCorrespondence.LF) (D D' : LocalCorrespondence.Ms x), D'.ψ = D.ψ → D'.dx = D.dx →
  ∀ (n m : ℕ) (σ : LocalCorrespondence.Irr x n) (τ : LocalCorrespondence.Irr x m) (s : ℂ), rankinSelbergGamma D' σ τ s = rankinSelbergGamma D σ τ s
def SplitMeanCommutesAverage : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QS G)
  (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E : SplitWhittakerFamily Q m Φ), GaugeW Q.D E.W₁ → GaugeW Q.D E.W₂ →
  ∀ (L : ℕ) (lv : ℕ → ℕ) (g₁ g₂ : Q.x.G (m + 1)),
    splitWhittakerAverage Q.D Q.Dm (m + 1) r' L lv (Q.SplitWhittakerOfTestFunction Φ) g₁ g₂ =
      ∫ o, E.f o * iteratedColumnAverage Q.D (m + 1) (r' + 1) lv (twistedColumnAverage Q.D (m + 1) r' L (E.W₁ o)) g₁ *
        iteratedColumnAverage Q.Dm (m + 1) (r' + 1) lv (twistedColumnAverage Q.Dm (m + 1) r' L (E.W₂ o)) g₂ ∂E.μ
def SplitWhittakerOfAverage : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QS G) (ω : Q.x.Kˣ →* ℂˣ)
  (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → ∀ (L : ℕ) (lv : ℕ → ℕ) (g₁ g₂ : Q.x.G (m + 1)),
  Q.SplitWhittakerOfTestFunction (Q.natPhi (m + 1) (r' + 1) lv (Q.latAvg (m + 1) r' L Φ)) g₁ g₂ = splitWhittakerAverage Q.D Q.Dm (m + 1) r' L lv (Q.SplitWhittakerOfTestFunction Φ) g₁ g₂

def SplitZetaMeanExchangeClaim : Prop := SplitZetaMeanExchange
def GammaIndependenceClaim : Prop := GammaIndependentOfMeasureDatum
def SplitMeanAverageOfGauge : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  UniformGaugeCompactTranslate → SplitMeanCommutesAverage (F := F) (k := k)
def SplitWhittakerOfAverageAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  SplitWhittakerOfAverage (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal

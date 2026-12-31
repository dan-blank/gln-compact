import ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.Hypotheses
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def blockSwapMatrix {K : Type} [Field K] (n r : ℕ) : Matrix (Fin n) (Fin n) K := Matrix.of fun i j =>
  if i.val < r then (if j.val = i.val + (n - r) then 1 else 0)
  else if n - r ≤ i.val then (if i.val = j.val + (n - r) then 1 else 0)
  else if i = j then 1 else 0
def QL.uT0 {K : Type} [Field K] {n : ℕ} (b : QL.Tri n → K) : Matrix (Fin n) (Fin n) K := Matrix.of fun i j =>
  if i = j then 1 else if h : i < j then b ⟨(i, j), h⟩ else 0

namespace QS
variable {G : Glob F k} (Q : QS G) {n : ℕ}
def splitLocalYElement (n r : ℕ) (bM : QL.InertMiddleCoordinates n r → Q.x.K) (bF : QL.OffBlockIndex n r → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K :=
  Matrix.of fun i j =>
  if i = j then 1 else if h : i < j ∧ ¬ j.val < r ∧ ¬ n - r ≤ i.val then
    (if h' : r ≤ i.val ∧ j.val < n - r then bM ⟨(i, j), h.1, h'.1, h'.2⟩ else bF ⟨(i, j), h.1, h.2.1, h.2.2, h'⟩)
  else 0
def splitSuperdiagonalCharacter (u : Matrix (Fin n) (Fin n) Q.x.K) : ℂ :=
  (Q.D.ψ (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then u i j else 0) : ℂ)
def SplitSliceIntegral (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Q.x.G r) : ℂ :=
  ((‖a₁.val.det‖ * ‖a₂.val.det‖ : ℝ) : ℂ) ^ (((n : ℂ) - r - 1) / 2) *
  ∫ b : ((QL.InertMiddleCoordinates n r → Q.x.K) × (QL.OffBlockIndex n r → Q.x.K)) × (QL.OffBlockIndex n r → Q.x.K),
    Φ ((upperLeftBlockEmbed n a₁.val * Q.splitLocalYElement n r b.1.1 b.1.2)⁻¹ * blockSwapMatrix n r * (upperLeftBlockEmbed n a₂.val * Q.splitLocalYElement n r 0 b.2)) *
      conj (Q.splitSuperdiagonalCharacter (Q.splitLocalYElement n r b.1.1 b.1.2)) * Q.splitSuperdiagonalCharacter (Q.splitLocalYElement n r 0 b.2)
    ∂(((Measure.pi fun _ => Q.splitQuotientMeasure).prod (Measure.pi fun _ => Q.D.dx)).prod (Measure.pi fun _ => Q.D.dx))
def slice (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (t : ℤ) (W₁ W₂ : Q.x.G r → ℂ) (s : ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ Q.D fun a₁ : Q.x.G r => ∫ b₁ : QL.Tri r → Q.x.K, LocalCorrespondence.iwasawaIntegral₂ Q.D fun a₂ : Q.x.G r => ∫ b₂ : QL.Tri r → Q.x.K,
    LocalCorrespondence.ev (fun c₁ : Q.x.G r => LocalCorrespondence.ev (fun c₂ : Q.x.G r =>
      if ‖c₁.val.det‖ * ‖c₂.val.det‖ = (Q.x.q : ℝ) ^ t then
        Q.SplitSliceIntegral n r Φ c₁ c₂ * W₁ c₁ * W₂ c₂ * ((‖c₁.val.det‖ * ‖c₂.val.det‖ : ℝ) : ℂ) ^ s else 0) (Q.uT b₂ * a₂.val))
      (Q.uT b₁ * a₁.val) ∂Measure.pi fun _ => Q.D.dx ∂Measure.pi fun _ => Q.D.dx
def splitProportionalityFactor (c : Fin 3 → kˣ) (ω₁ ω₂ : Q.x.Kˣ →* ℂˣ) (s : ℂ) : ℂ :=
  let av : k → ℝ := fun a => ‖algebraMap k Q.x.K a‖ * ‖algebraMap k Q.x.K (G.c.σ a)‖
  ((av (c 0) : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((av (c 1) : ℝ) : ℂ) ^ s *
    (ω₁ (Units.map (algebraMap k Q.x.K).toMonoidHom (c 2)) : ℂ) *
    (ω₂ (Units.map ((algebraMap k Q.x.K).comp G.c.σ.toRingHom).toMonoidHom (c 2)) : ℂ)
end QS

namespace QS
variable {G : Glob F k} (Q : QS G)
def flickerIntegral {r' : ℕ} (W₁ W₂ : Q.x.G (r' + 1) → ℂ) (Fs : (Fin (r' + 1) → Q.y.K) → ℂ) (z : ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ Q.Dy fun h : Q.y.G (r' + 1) => LocalCorrespondence.ev W₁ (Q.up h).val * LocalCorrespondence.ev W₂ (Q.up h).val * Fs (h.val (Fin.last r')) *
    ((‖Q.e.f h.val.det‖ : ℝ) : ℂ) ^ z
def dualFlickerIntegral {r' : ℕ} (W₁ W₂ : Q.x.G (r' + 1) → ℂ) (Fs : (Fin (r' + 1) → Q.y.K) → ℂ) (z : ℂ) : ℂ :=
  Q.flickerIntegral (LocalCorrespondence.tilde W₁) (LocalCorrespondence.tilde W₂) (LocalCorrespondence.hat Q.Dy Fs) z
end QS

def GamFlatS (G : Glob F k) (Q : QS G) {r' : ℕ} (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)) (pa pb : Polynomial ℂ) : Prop :=
  pb ≠ 0 ∧ ∀ W₁ ∈ σ₁.Wh Q.D.ψ⁻¹, ∀ W₂ ∈ σ₂.Wh Q.D.ψ, ∀ Fs : (Fin (r' + 1) → Q.y.K) → ℂ, IsLocallyConstant Fs →
    HasCompactSupport Fs → ∃ ra rb rda rdb : Polynomial ℂ, rb ≠ 0 ∧ rdb ≠ 0 ∧
      (∃ c : ℝ, ∀ z : ℂ, c < z.re → Q.flickerIntegral W₁ W₂ Fs z * rb.eval ((Q.y.q : ℂ) ^ (-z)) = ra.eval ((Q.y.q : ℂ) ^ (-z))) ∧
      (∃ c : ℝ, ∀ z : ℂ, c < z.re → Q.dualFlickerIntegral W₁ W₂ Fs z * rdb.eval ((Q.y.q : ℂ) ^ (-z)) = rda.eval ((Q.y.q : ℂ) ^ (-z))) ∧
      ∀ z : ℂ, rda.eval ((Q.y.q : ℂ) ^ (-(1 - z))) * rb.eval ((Q.y.q : ℂ) ^ (-z)) * pb.eval ((Q.y.q : ℂ) ^ (-z)) =
        pa.eval ((Q.y.q : ℂ) ^ (-z)) * ra.eval ((Q.y.q : ℂ) ^ (-z)) * rdb.eval ((Q.y.q : ℂ) ^ (-(1 - z)))
def SplitFlickerGammaFactorExists : Prop := ∀ (G : Glob F k) (Q : QS G) (r' : ℕ) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (r' + 1)), σ₁.Generic → σ₂.Generic →
  ∃ pa pb : Polynomial ℂ, GamFlatS G Q σ₁ σ₂ pa pb

structure SplitWhittakerFamily {G : Glob F k} (Q : QS G) (m : ℕ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) where
  Ω : Type
  [top : TopologicalSpace Ω]
  [cpt : CompactSpace Ω]
  [ms : MeasurableSpace Ω]
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  τ₁ : Ω → LocalCorrespondence.Irr Q.x (m + 1)
  τ₂ : Ω → LocalCorrespondence.Irr Q.x (m + 1)
  temp : ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ o,
    (r Q.x (m + 1) (τ₁ o)).IsTemperedParameter ∧ (r Q.x (m + 1) (τ₂ o)).IsTemperedParameter
  W₁ : Ω → Q.x.G (m + 1) → ℂ
  W₂ : Ω → Q.x.G (m + 1) → ℂ
  wh : ∀ o, W₁ o ∈ (τ₁ o).Wh Q.D.ψ ∧ W₂ o ∈ (τ₂ o).Wh Q.D.ψ⁻¹
  one : ∀ o, W₁ o 1 = 1 ∧ W₂ o 1 = 1
  level : ∃ V ∈ 𝓝 (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K), ∀ o (g h : Q.x.G (m + 1)), h.val ∈ V →
    W₁ o (g * h) = W₁ o g ∧ W₂ o (g * h) = W₂ o g ∧ ∀ s, Φ (h.val⁻¹ * s) = Φ s ∧ Φ (s * h.val) = Φ s
  meas : ∀ g₁ g₂, Measurable (fun o => W₁ o g₁ * W₂ o g₂)
  f : Ω → ℂ
  fb : ∃ C, ∀ o, ‖f o‖ ≤ C
  integ : ∀ g₁ g₂, Integrable (fun o => f o * W₁ o g₁ * W₂ o g₂) μ
  mean : ∀ g₁ g₂, Q.SplitWhittakerOfTestFunction Φ g₁ g₂ = ∫ o, f o * W₁ o g₁ * W₂ o g₂ ∂μ
  gmeas : ∀ (r : ℕ) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x r) (s : ℂ),
    Measurable (fun o => rankinSelbergGamma Q.D (τ₁ o) σ₁ s * rankinSelbergGamma Q.Dm (τ₂ o) σ₂ s)
attribute [instance] SplitWhittakerFamily.top SplitWhittakerFamily.cpt SplitWhittakerFamily.ms

def SplitUnramifiedWhittakerClaim : Prop := SplitUnramifiedWhittakerValue (F := F) (k := k)
def L5S : Prop := SplitFlickerGammaFactorExists (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal

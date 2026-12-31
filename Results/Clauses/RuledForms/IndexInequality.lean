import Mathlib

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Set
open scoped NumberField.AdeleRing

namespace MainClauses.RuledForms

universe u

structure RuledForm (𝒩 : Type*) [AddCommGroup 𝒩] [Module ℝ 𝒩] where
  T : LinearMap.BilinForm ℝ 𝒩
  symm : ∀ D D', T D D' = T D' D
  z : 𝒩
  z' : 𝒩
  z_sq : T z z = 0
  z'_sq : T z' z' = 0
  z_mul_z' : T z z' = 1

inductive Place (F : Type u) [Field F] : Type u
  | inf (w : InfinitePlace F)
  | fin (v : HeightOneSpectrum (𝓞 F))

variable {F : Type u} [Field F] [NumberField F]

def resCard (v : HeightOneSpectrum (𝓞 F)) : ℝ := (Ideal.absNorm v.asIdeal : ℝ)

namespace Place

def Completion : Place F → Type u
  | .inf w => w.Completion
  | .fin v => v.adicCompletion F

instance : (v : Place F) → NormedField v.Completion
  | .inf w => (inferInstance : NormedField w.Completion)
  | .fin v => (inferInstance : NormedField (v.adicCompletion F))

instance (v : Place F) : MeasurableSpace v.Completion := borel _

instance (v : Place F) : BorelSpace v.Completion := ⟨rfl⟩

def module : (v : Place F) → v.Completion → ℝ
  | .inf w, y => ‖y‖ ^ w.mult
  | .fin _, y => ‖y‖

def IsFiniteHaar (v : HeightOneSpectrum (𝓞 F)) (μ : Measure (Place.fin v).Completion) : Prop :=
  μ.IsAddHaarMeasure ∧ μ (Metric.sphere 0 1) = ENNReal.ofReal (Real.log (resCard v))

open Classical in
def localAdditiveHaarMeasure : (v : Place F) → Measure v.Completion
  | .inf w =>
    if hw : w.IsReal then
      (2 : ENNReal)⁻¹ • Measure.comap
        (fun y : (Place.inf w).Completion =>
          InfinitePlace.Completion.extensionEmbeddingOfIsReal hw y) volume
    else
      (ENNReal.ofReal Real.pi)⁻¹ • Measure.comap
        (fun y : (Place.inf w).Completion => InfinitePlace.Completion.extensionEmbedding w y) volume
  | .fin v => Classical.epsilon (IsFiniteHaar v)

def multiplicativeHaarMeasure (v : Place F) : Measure v.Completion :=
  v.localAdditiveHaarMeasure.withDensity fun y => ENNReal.ofReal (v.module y)⁻¹

open Classical in
def kernel : (v : Place F) → v.Completion → ℝ → v.Completion → ℝ
  | .inf w, γ, κ, u =>
    if w.IsReal then (Real.sqrt (‖u - γ‖ ^ 2 + κ ^ 2))⁻¹ else (‖u - γ‖ ^ 2 + κ ^ 2)⁻¹
  | .fin _, γ, κ, u => (max ‖u - γ‖ κ)⁻¹

open Classical in
def single : (v : Place F) → v.Completion → 𝔸[F]
  | .inf w, y => (Pi.single (M := fun w : InfinitePlace F => w.Completion) w y, 0)
  | .fin v, y =>
    (0, RestrictedProduct.single
      (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) v y)

def idele : (v : Place F) → v.Completionˣ → 𝔸[F]ˣ
  | .inf w, u => IdeleGroup.ofCompletion (𝓞 F) F w u
  | .fin v, u => IdeleGroup.ofAdicCompletion (𝓞 F) F v u

end Place

def fibreIntegral (v : Place F) (φ : 𝔸[F] → ℝ) : ℝ := ∫ y, φ (v.single y) ∂v.multiplicativeHaarMeasure

def thetaSum (φ : 𝔸[F] → ℝ) (a : 𝔸[F]ˣ) : ℝ := ∑' t : F, φ (a * algebraMap F 𝔸[F] t)

inductive ModelComb : Type
  | node (i : ℤ)
  | edge (i : ℤ) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1)
  | tooth (i : ℤ) (s : ℝ) (hs : 0 < s)

end MainClauses.RuledForms

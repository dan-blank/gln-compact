import AbcConjecture.NumberFields.Vojta.PlaceClasses.Main
import AbcConjecture.NumberFields.Vojta.PolynomialModel.Statement
import AbcConjecture.NumberFields.Vojta.Cover.Statement
import AbcConjecture.NumberFields.Vojta.SmallRelationDescent.Statement
import AbcConjecture.NumberFields.Superelliptic.Statement

noncomputable section
namespace AbcNumberFields.Free
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcVojtaHyperbolicity V
open AbcFoundations.JetTheory (Kb)

structure Chart (E F : Type) [Field E] [Field F] [Algebra E F] (d : ℕ) {φ ζ : Type} (z : φ → ζ → F) where
  θ : F
  ε : φ → F
  g : Fin d → E
  a : φ × Option ζ → Fin d → E
  root : θ ^ d + ∑ j, g j • θ ^ (j : ℕ) = 0
  generates : IntermediateField.adjoin E {θ} = ⊤
  coordinates : ∀ f o, o.elim 1 (z f) * ε f = ∑ j, a (f, o) j • θ ^ (j : ℕ)

namespace Chart
variable {E F : Type} [Field E] [Field F] [Algebra E F] {d : ℕ} {φ ζ : Type} [Fintype φ] {z : φ → ζ → F}
  (κ : Chart E F d z)
def weight (β : φ → F) (N : ℕ) : F := ∑ f, κ.ε f ^ N / β f
def different : F := d * κ.θ ^ (d - 1) + ∑ j, κ.g j • ((j : ℕ) * κ.θ ^ ((j : ℕ) - 1))
def gain (β : φ → F) (N M : ℕ) : E := (Algebra.norm E (κ.weight β N) * Algebra.norm E κ.different ^ M)⁻¹
def tower : Fin d ⊕ (φ × Option ζ) × Fin d → E := Sum.elim κ.g fun q => κ.a q.1 q.2
end Chart

def Approximation : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  (∀ (x : 𝓞 F) (m : ℕ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
    ht (y : F) ≤ Real.log m + C * (1 + Real.log |(discr F : ℝ)|)) ∧
  ∀ (x : (F →+* ℂ) → ℂ) (L : ℝ), 0 ≤ L → (∀ τ, x (ComplexEmbedding.conjugate τ) = star (x τ) ∧ ‖x τ‖ ≤ 1) →
    ∃ y : F, (∀ τ : F →+* ℂ, ‖τ y - x τ‖ ≤ Real.exp (-L)) ∧ ht y ≤ L + C * (1 + Real.log |(discr F : ℝ)|)

def Charts : Prop := ∀ (φ ζ : Type) [Fintype φ] [Fintype ζ] (d₀ N M : ℕ) (C : ℝ), 0 < N → ∃ C' : ℝ,
  ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), finrank ℚ F = d₀ →
    (∀ 𝔭 : Ideal (𝓞 E), 𝔭.IsMaximal → finrank E F ^ 2 < Ideal.absNorm 𝔭) → 1 ≤ J → Real.log |(discr F : ℝ)| ≤ C * J →
    (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (w : InfinitePlace F) i, w (z (a w) i) ≤ 1) →
    ∃ (κ : Fin 3 → Chart E F (finrank E F) z) (b' : FinitePlace E → Fin 3),
      (∀ j, (κ j).weight β N ≠ 0 ∧ ht (κ j).θ ≤ C' * J ∧ ∀ f, ht ((κ j).ε f) ≤ C' * J) ∧
      (∀ (v : FinitePlace E) i, v ((κ (b' v)).tower i) ≤ 1) ∧ (∀ (v : InfinitePlace E) i, v ((κ 0).tower i) ≤ 1) ∧
      orderSum β a b - M * Real.log |(discr F : ℝ)| - C' ≤ orderSum (fun j => (κ j).gain β N M) (fun _ => 0) b'
end AbcNumberFields.Free

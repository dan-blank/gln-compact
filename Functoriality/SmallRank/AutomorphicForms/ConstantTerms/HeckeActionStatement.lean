import Functoriality.SmallRank.Analysis.ExponentialPolynomials.Statement

namespace CellEstimates.MirabolicSeriesAndConstantTerms
open MeasureTheory CellEstimates.ExpPolynomialsAndLatticeHeights

def Kills {r : ℕ} {B : Type} [AddCommGroup B] [Module ℂ B] (Q : Polynomial ℂ) (i : Fin r) (α : ℝ)
    (H : (Fin r → ℝ) → B) : Prop := ∀ z, polyShift Q α (fun x => H (Function.update z i x)) = 0

def LogIrr : Prop :=
  ∀ p p' a b : ℕ, p.Prime → p'.Prime → p ≠ p' → 0 < a → 0 < b →
    Irrational (Real.log (p ^ a : ℕ) / Real.log (p' ^ b : ℕ))

def InTensor {Z B : Type} [AddCommGroup B] [Module ℂ B] (E : Submodule ℂ (Z → ℂ)) (H : Z → B) : Prop :=
  ∃ (m : ℕ) (e : Fin m → Z → ℂ) (b : Fin m → B), (∀ j, e j ∈ E) ∧ ∀ z, H z = ∑ j, e j z • b j

def HeckeFormula : Prop :=
  ∀ (G : Type) [Group G] [MeasurableSpace G] [MeasurableMul G] (K V L : Subgroup G),
    MeasurableSet (K : Set G) →
  ∀ (μ : Measure G) (μV : Measure V) (μL : Measure L) [μ.IsMulLeftInvariant]
    [μV.IsMulLeftInvariant] [μL.IsMulLeftInvariant], μ K = 1 → μV {υ | υ.1 ∈ K} = 1 →
    μL {y | y.1 ∈ K} = 1 → (∀ g, ∃ υ ∈ V, ∃ y ∈ L, ∃ κ ∈ K, g = υ * y * κ) →
    (∀ y ∈ L, ∀ υ ∈ V, y * υ * y⁻¹ ∈ V) → (∀ υ ∈ V, ∀ y ∈ L, υ * y ∈ K → υ ∈ K ∧ y ∈ K) →
  ∀ δ : L → NNReal, (∀ (y : L) (E : Set G), MeasurableSet E →
      μV {υ | y.1⁻¹ * υ.1 * y.1 ∈ E} = δ y * μV {υ | υ.1 ∈ E}) →
  ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (f : G → ℂ) (Φ : G → B),
    (∀ g, ∀ κ ∈ K, f (g * κ) = f g) → (∃ T : Finset G, ∀ g, f g ≠ 0 → ∃ t ∈ T, t⁻¹ * g ∈ K) →
    (∀ g, ∀ κ ∈ K, Φ (g * κ) = Φ g) → (∀ g, ∀ υ ∈ V, Φ (υ * g) = Φ g) →
    ∫ g, f g • Φ g ∂μ = ∫ y : L, (((δ y : ℝ) : ℂ)⁻¹ * ∫ υ : V, f (υ * y) ∂μV) • Φ y ∂μL

end CellEstimates.MirabolicSeriesAndConstantTerms

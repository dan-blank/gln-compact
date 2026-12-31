import Mathlib

open MeasureTheory Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Classical

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg

class LocallyCompactBorelGroup (G : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] : Prop where
  grp : IsTopologicalGroup G
  lc : LocallyCompactSpace G
  sc : SecondCountableTopology G
  t2 : T2Space G
  borel₂ : BorelSpace G
attribute [instance] LocallyCompactBorelGroup.grp LocallyCompactBorelGroup.lc LocallyCompactBorelGroup.sc LocallyCompactBorelGroup.t2 LocallyCompactBorelGroup.borel₂

section
variable {G G' H Λ Λ' : Type} [Group G] [Group G'] [Group H] [Group Λ] [Group Λ']
def Exact [MeasurableSpace G] (j : Λ →* G) (D : Set G) : Prop := MeasurableSet D ∧ ∀ g, ∃! γ, j γ * g ∈ D
def Disc [TopologicalSpace G] (j : Λ →* G) : Prop := ∀ K, IsCompact K → (j ⁻¹' K).Finite
def ker (j : Λ →* G) (h : G → ℂ) (x y : G) : ℂ := ∑' γ, conj (h (x⁻¹ * j γ * y))
def Kills (ι : H →* G) (B : H →₀ ℂ) (w : G → ℂ) : Prop := ∀ g, (B.sum fun y c => c * w (g * ι y)) = 0
def Like (ι : H →* G) (φ : G → ℂ) (ι' : H →* G') (w : G' → ℂ) : Prop := ∀ B, Kills ι B φ → Kills ι' B w
def Auto [TopologicalSpace G] (j : Λ →* G) (w : G → ℂ) : Prop := Continuous w ∧ (∃ C, ∀ g, ‖w g‖ ≤ C) ∧ ∀ γ g, w (j γ * g) = w g
def Typed (h w : G → ℂ) : Prop := ∀ κ c, (∀ y, h (κ⁻¹ * y) = c * h y) → ∀ g, w (g * κ) = c * w g
def Splits (ι : H →* G) (φ : G → ℂ) (ι' : H →* G') (h : G' → ℂ) : Prop :=
  ∀ y, h y ≠ 0 → ∃ a κ, y = a * ι' κ ∧ (∀ g, φ (g * ι κ) = φ g) ∧ ∀ b, Commute a (ι' b)
def trace [MeasurableSpace G] (j : Λ →* G) (m : Measure G) (D : Set G) (h : G → ℂ) (p : G) : ℂ :=
  ∫ x in D, ∫ g, h g * ker j h x (x * g * p) ∂m ∂m
structure Side [TopologicalSpace G] [MeasurableSpace G] (j : Λ →* G) (m : Measure G) (D : Set G) (h : G → ℂ) : Prop where
  haar : m.IsHaarMeasure ∧ m.IsMulRightInvariant
  exact : Exact j D
  disc : Disc j
  fin : m D ≠ ⊤
  cont : Continuous h ∧ HasCompactSupport h
  bdd : ∃ C : NNReal, ∀ x, eLpNorm (ker j h x) 2 (m.restrict D) ≤ C
structure Over [TopologicalSpace G] [TopologicalSpace G'] (ν : G →* G') (G₁ : Subgroup G) : Prop where
  cont : Continuous ν
  opn : IsOpen (G₁ : Set G)
  onto : ∀ y, ∃ x ∈ G₁, ν x = y
  proper : ∀ K, IsCompact K → IsCompact ((G₁ : Set G) ∩ ν ⁻¹' K)
end

def CyclicSubspaceProjection : Prop := ∀ (V V' H X X' : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [CompleteSpace V'] [TopologicalSpace.SeparableSpace V'] [Group H] [MeasurableSpace X] [MeasurableSpace X']
  (μ : Measure X) (μ' : Measure X') [IsFiniteMeasure μ] [IsFiniteMeasure μ'] (ρ : H →* (V →L[ℂ] V)) (ρ' : H →* (V' →L[ℂ] V'))
  (k l : X → V) (k' l' : X' → V') (C : ℝ) (𝔅 : Set (H →₀ ℂ)) (E : V →L[ℂ] V) (E' : V' →L[ℂ] V'),
  (∀ y, star (ρ y) = ρ y⁻¹ ∧ star (ρ' y) = ρ' y⁻¹) → AEStronglyMeasurable k μ → AEStronglyMeasurable l μ → AEStronglyMeasurable k' μ' →
  AEStronglyMeasurable l' μ' → (∀ x, ‖k x‖ ≤ C ∧ ‖l x‖ ≤ C) → (∀ x, ‖k' x‖ ≤ C ∧ ‖l' x‖ ≤ C) → IsStarProjection E → IsStarProjection E' →
  (∀ w, E w = w ↔ ∀ B ∈ 𝔅, (B.sum fun y c => c • ρ y w) = 0) → (∀ w, E' w = w ↔ ∀ B ∈ 𝔅, (B.sum fun y c => c • ρ' y w) = 0) →
  (∀ y, ∫ x, ⟪l x, ρ y (k x)⟫_ℂ ∂μ = ∫ x, ⟪l' x, ρ' y (k' x)⟫_ℂ ∂μ') → ∫ x, ⟪l x, E (k x)⟫_ℂ ∂μ = ∫ x, ⟪l' x, E' (k' x)⟫_ℂ ∂μ'

def Two (P : ∀ (G G' Λ Λ' : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G']
    [Group Λ] [Group Λ'], (Λ →* G) → (Λ' →* G') → Measure G → Set G → Prop) : Prop :=
  ∀ (G G' Λ Λ' : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] [LocallyCompactBorelGroup G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [LocallyCompactBorelGroup G']
    [Group Λ] [Group Λ'] [Countable Λ] [Countable Λ'] j j' m D, P G G' Λ Λ' j j' m D

end GeneralLinearForms.JacquetLanglandsSteinberg

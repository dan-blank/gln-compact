import GaussianModel.FormsAsCovers.Sheaf.GoodSheaves
import Mathlib.Algebra.Polynomial.AlgebraMap

noncomputable section

namespace FormsAsCovers.Sheaf

open CategoryTheory Limits Filter Free

abbrev Ranks (P : Type*) [Category P] := ∀ ⦃V W : P⦄, (V ⟶ W) → ℝ

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]

variable (𝒜) in
structure Pencil where
  deg : G
  x : B
  y : B
  x_mem : x ∈ 𝒜 deg
  y_mem : y ∈ 𝒜 deg
  x_comm (b : B) : Commute x b
  y_comm (b : B) : Commute y b

variable (ρ : Ranks (Free 𝒜)) (Pos : Set G)

def Flat (h : G) : Prop := ∀ ⦃V W : Free 𝒜⦄ (g : V ⟶ W), V.In {a | a - h ∈ Pos} → W.In {a | a - h ∈ Pos} → ∀ ε > 0,
  ∃ (N : Free 𝒜) (k : N ⟶ V), N.In Pos ∧ k ≫ g = 0 ∧ ρ (𝟙 V) ≤ ρ k + ρ g + ε

def Spans (e a : G) (𝒳 : Set (Bool → B)) (c : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (f : cells 𝒜 ι e ⟶ cells 𝒜 Bool a), (∀ i, (mat f · i) ∈ 𝒳) → ρ f ≤ c

def Separate {A : Type*} [Ring A] (R : ℕ) (Λ : Bool → A) : Prop :=
  ∃ T : Bool → Finset ℕ, Disjoint (T true) (T false) ∧ ∀ s, T s ⊆ .Icc 1 R ∧ (∏ t ∈ T s, (.X - t) : Polynomial ℤ).aeval (Λ s) = 0

end FormsAsCovers.Sheaf

import GaussianModel.FormsAsCovers.NearClass.Archimedean.PolynomialLimit

namespace FormsAsCovers.Infinity.True.Single

open Tests Filter Topology Near.Arch
open MvPolynomial (X)

noncomputable section

variable {P : Type} {Y : Space P}

def inner (z υ : P → ℝ) : P → ℝ := (2 : ℝ) • z - (3 : ℝ) • υ

def outer (z υ : P → ℝ) : P → ℝ := (3 : ℝ) • υ - z

def IsFactor (Y : Space P) (z Z g : P → ℝ) : Prop := ∃ R ≥ (1 : ℝ), (∀ p, |g p| ≤ R) ∧ Y.Dominates (R • Z) (z * g) ∧ Y.Dominates (R • Z) (z * g ^ 2)

abbrev Series (P : Type) := ℕ → List ((P → ℝ) × Tests.Poly P)

structure Data (Y : Space P) where
  (z υ : P → ℝ)
  (V E τ : P → ℝ)
  Z : P → ℝ
  Det : P → ℂ → ℝ → Prop
  Strip : ℂ → (P → ℝ) → Prop
  ζ : ℕ → Tests.Poly P
  theories : Filter (Sheaves P × ℝ)

namespace Data

variable (d : Data Y)

def D : P → ℝ := (d.υ ⊓ d.E) ⊔ 0

def Holds (Q : ∀ T : Sheaves P, ℝ → (T.Ob → ℝ) → Prop) : Prop := ∀ᶠ x in d.theories, ∀ χ, x.1.IsTest (fun _ => True) 1 χ → Q x.1 x.2 χ

end Data

end

end FormsAsCovers.Infinity.True.Single

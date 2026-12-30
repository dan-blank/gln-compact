module
public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.Curve
public import AbcConjecture.Foundations.JetTheory.Lifts.InductionStages
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Statement
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Doubling.Curve
public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.Fiber

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Double
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone
variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ}
structure _root_.AbcNumberFields.LiftsT.Setup (d : Degree A) {s : Sc} (𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : NameSampleSpace → ℤ
  Y : NameSampleSpace → ℤ
  locX : Loc X
  locY : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  rat₁ : IsRat d y₁ ((AbcNumberFields.LiftsT.tt s) + 1) D₁
  rat₂ : IsRat d y₂ ((AbcNumberFields.LiftsT.tt s) + 1) D₂
  lift₁ : AbcNumberFields.LiftsT.IsLift 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.TowerInterpolant j α) X
  lift₂ : AbcNumberFields.LiftsT.IsLift 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → Ren
  E₁ : ∀ p : PrimeWindow₂ C₀ s.J, NameSampleSpace → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : PrimeWindow₂ C₀ s.J, NameSampleSpace → ZMod ((p.1 : ℕ) ^ n)
  unif : ∀ p, Unif (pair (E₁ p) (E₂ p))
  hat : ∀ p v, Hat s (ln (E₁ p) (E₂ p) (node k v)) (variableMap₂ (g v) X) ∧ Hat s (E₂ p) (variableMap₂ (g v) Y)
abbrev _root_.AbcNumberFields.LiftsT.Setup.x {s : Sc} {𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : AbcNumberFields.LiftsT.Setup d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p : PrimeWindow₂ C₀ s.J)
    (v : Fin k) : (𝒮 p).W.M.F := lab (𝒮 p).T j α (ln (U.E₁ p) (U.E₂ p) (node k v)) (U.E₂ p)
variable (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include hA h₀
end AbcFoundations.JetTheory.Double

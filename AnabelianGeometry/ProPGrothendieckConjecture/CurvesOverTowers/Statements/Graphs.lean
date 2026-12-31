import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.ClassesWithoutForms

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal PowerSeries
open scoped Topology Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X X' : ClosedCurveField p} (A : CurveWithCusps X) (A' : CurveWithCusps X') (e : X.Au → ℤ_[p]) (d : SheetWithZero 2 X) (R : Subgroup (X.Au × X'.Au))
def IsPointOnSheet : Prop := (∀ m ≠ 0, ∀ n, d.τ (n * m) ^ m = d.τ n) ∧ d.τ 0 = 1 ∧ d.c = 0 ∧ d.cl = 0 ∧ d.V ∉ A.C ∧ A.AllClassesExpandOnSheet (d.τ 1) d.V d.ρ d.b ∧ ‖d.z‖ ≤ ‖d.ρ‖ ∧ d.z ≠ 0
def FormVanishesToOrder (μ : ℕ) : Prop := ∀ φ, IsFormSeriesOnSheet A e d φ → ∀ j < μ, dv φ d.z j = 0
def HasZerosOfExactOrders {k : ℕ} (d : Fin k → SheetWithZero 2 X) (μ : Fin k → ℕ) : Prop := ∀ i, (IsPointOnSheet A (d i) ∧ IsFormSeriesOnSheet A e (d i) (d i).φ ∧ μ i ≠ 0 ∧ FormVanishesToOrder A e (d i) (μ i) ∧ ¬ FormVanishesToOrder A e (d i) (μ i + 1)) ∧ ∀ j, ∀ s ∈ A.J, ∀ W ∈ (d i).P, s • W ∈ (d j).P → i = j
def IsArtinSchreierVertexOfOrder {N : ℕ} (ν : ℕ) (v : SheetVertexData X) (χ : X.Au → ZMod N) : Prop := Transcendental (Qb p) v.t ∧ A.J ≤ X.PointwiseFixingSubgroup {v.t} ∧ PadicSimpsonCocycles.IsSheetOverDisc X v.t ∅ {s ∈ A.J | p • χ s = 0} v.V v.ρ v.b ∧ (∀ W ∈ v.P, W ∉ A.C ∧ v.y ∈ W ∧ ‖X.ev W v.y ^ p - X.ev W v.y - v.S W ^ ν‖ < 1) ∧
  (∃ s ∈ A.J, p • χ s = 0 ∧ χ s ≠ 0) ∧ ∀ s ∈ A.J, p • χ s = 0 → (χ s = 0 → s v.y = v.y) ∧ (χ s ≠ 0 → ∃ j : ℕ, ¬ p ∣ j ∧ ∀ W ∈ v.P, ‖X.ev (s • W) v.y - X.ev W v.y - j‖ < 1)
end
def ZeroCountLowerBound : Prop := ForallCurvesWithCusps fun p _ _ A => ∀ e r c, A.IsHyperbolic₂ → A.C = ∅ → A.RankCuspCondition r c → A.IsPadicClass p e → ¬ IsClassWithoutForm A e → ∃ (k : ℕ) (d : Fin k → _) (μ : Fin k → ℕ), HasZerosOfExactOrders A e d μ ∧ r ≤ ∑ i, μ i
def SimpleZerosLiftsValues : Prop := ForallCurvesWithCusps fun p _ _ A => (∀ e d, HasZerosOfExactOrders A e ![d] ![1] ↔ IsSimpleZeroOffCusps A e d) ∧ ∀ A₁, A.IsCoveringWithSameCusps A₁ → (∀ e k (d : Fin k → _) μ (j : ℕ) e₁, HasZerosOfExactOrders A e d μ → A₁.IsPadicClass p e₁ → Set.indicator A₁.J e = p ^ j • e₁ →
    ∃ (k₁ : ℕ) (d₁ : Fin k₁ → _) (f : Fin k₁ → Fin k), HasZerosOfExactOrders A₁ e₁ d₁ (μ ∘ f) ∧ (∀ i, LiesOverPoint₃ A (d (f i)) (d₁ i)) ∧ ∑ i, μ (f i) = (∑ i, μ i) * A₁.J.relIndex A.J) ∧
  ∀ d d₁, IsPointOnSheet A d → IsPointOnSheet A₁ d₁ → LiesOverPoint₃ A d d₁ → (∀ b μ, A.IsPadicClass p b → (FormVanishesToOrder A b d μ ↔ FormVanishesToOrder A₁ (Set.indicator A₁.J b) d₁ μ)) ∧ ∀ d₂, (∀ s ∈ A.J, A₁.NormalisesGroupAndCusps s) → IsPointOnSheet A₁ d₂ → LiesOverPoint₃ A d d₂ → ∃ δ ∈ A.J, ∀ b μ, FormVanishesToOrder A₁ b d₁ μ → FormVanishesToOrder A₁ (cj ℤ_[p] δ b) d₂ μ
def ZeroSplits : Prop := ForallCurvesWithCusps fun p _ _ A => ∀ e b d μ ν, HasZerosOfExactOrders A e ![d] ![μ] → A.IsPadicClass p b → ν ≤ μ → FormVanishesToOrder A b d ν → ¬ FormVanishesToOrder A b d (ν + 1) → ∀ᶠ a : ℤ_[p] in 𝓝[≠] 0,
  ∃ (k : ℕ) (d₁ : Fin k → _) (μ₁ : Fin k → ℕ), HasZerosOfExactOrders A (e + a • b) d₁ μ₁ ∧ ∑ i, μ₁ i = μ ∧ ∀ i, (d₁ i).P ⊆ d.P ∧ (μ₁ i = 1 ∨ μ₁ i = ν ∧ LiesOverPoint₃ A d (d₁ i))
end ProPGrothendieck.CurvesOverTowers

module

public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting
public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting.LowerBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MinimizerSplitting
open HCone

theorem dist_move_le {X : Type} [MetricSpace X] [MulAction Ren X] [IsIsometricSMul Ren X] (g : Ren) (x y : X) :
    dist (g • x) x ≤ dist (g • y) y + 2 * dist x y := by
  linarith [dist_triangle4 (g • x) (g • y) y x, _root_.dist_smul g x y, dist_comm y x]

section
variable {K : Type} [Field K] [Infinite K] {W : LeveledPartitionPartyModel K} {ι Δ : Type} [Fintype ι]

def Splits (L : CurveLat W.M W.mass) (ν : ι → K) (ϑ R τ D : ℝ) (Z : NameSampleSpace → Δ) (z : ι → W.M.F) (u : W.M.F) : Prop :=
  ∀ {Γ : Type} [Fintype Γ] (E : NameSampleSpace → Γ) (x xc : ι → W.M.F) (x₀ : W.M.F) (χ : Fil L.S) (g : Ren) (δ : ℝ),
    Unif E → Indep E Z → (∀ i, InInvariantPolarCone (x i) ∧ Fix E (x i) ∧ InRange (xc i) R ∧ dist (xc i) (x i) ≤ τ) → InInvariantPolarCone x₀ →
    Fix E x₀ → InRange χ R → L.dgF χ ≠ ∞ → ϑ * (L.dgF χ).toReal ≤ 1 → (∀ i, dist (L.evF (ν i) χ) (x i) ≤ 3) →
    dist (L.evF 0 χ) x₀ ≤ 3 → (∀ i, dist (g • (xc i ⊞₂ z i)) (xc i ⊞₂ z i) ≤ δ) →
    dist (g • (x₀ ⊞₂ u)) (x₀ ⊞₂ u) ≤ δ + D
end

end AbcFoundations.JetTheory.MinimizerSplitting

module

public import AbcConjecture.Foundations.JetTheory.Lifts.Shadow
public import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime.FirstShadow
import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime.TwoSidedOrder

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone LocalCut

variable {p : ℕ} [Fact p.Prime] {W : ResData p} {Γ : Type} [W.IsDense]
theorem mod_near [Fintype Γ] [AddCommGroup Γ] {δ τ : ℝ} {x : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : LeUpToDist δ x fun E => ϱ • FZ W E) {E E' : NameSampleSpace → Γ} (hE : Unif E) (hE' : Unif E')
    (hτ : pr (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) :=
  mod_fano hx h hE hE' hτ h2

end AbcFoundations.JetTheory

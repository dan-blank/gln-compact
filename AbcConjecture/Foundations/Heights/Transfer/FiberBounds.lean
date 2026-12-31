module

public import AbcConjecture.Foundations.Heights.Transfer.Place
import AbcConjecture.Foundations.Heights.PlaceIncrements.OneIndex
public import AbcConjecture.Foundations.Heights.Transfer.Reduction
public import AbcConjecture.Foundations.Heights.Variables.MostPrimes
public import AbcConjecture.Foundations.Heights.ShearDivision.Residues
import AbcConjecture.Foundations.Heights.ZetaClasses.OnePrime
import AbcConjecture.Foundations.Heights.LimitSpace.FlatCones
import AbcConjecture.Foundations.Heights.TameOperations.RoundingAndShifts
import AbcConjecture.Foundations.Heights.FiberClasses.Reduction

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights

open HCone FiberClasses
namespace Setup
variable {R : Regime} (S : Setup R)
structure FibData {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntVariableSeq) (α γ : σ) (w : σ × Fin R.n → ℝ≥0) (k : ℕ)
    (N : Fin k → ℤ) (a : ℝ≥0) where
  g : Fin k → GroupSeq
  g_one : ∀ v, N v = 0 → g v = 1
  g_Z : ∀ v δ, R.AlmostEqual (g v • Z δ) (Function.update Z α (Z α + (fun _ => N v : IntegerSeq) • Z γ) δ)
  zt : ℕ → S.A.M.F
  rep : S.Rep zt (S.clip a (S.K Z w)).1
  ht : S.ht zt ≤ S.D (S.K Z w)
  E : ℕ → Arith.IntegerNodeData S.A k
  gz : ∀ i v, (E i).gz v = !![1, -N v; 0, 1]
  z : ∀ i v, (E i).z v = g v i • zt i
  range : ∀ i v, (E i).R v = ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  H : ℕ
  H_eq : ∀ i, (E i).H = H

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntVariableSeq} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}
  {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0}

end Setup

end AbcFoundations.Heights

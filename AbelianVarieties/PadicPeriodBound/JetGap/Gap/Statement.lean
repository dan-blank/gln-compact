import AbelianVarieties.PadicPeriodBound.JetGap.TwoJetOrders
import AbelianVarieties.PadicPeriodBound.JetGap.GradingWithCuts
import AbelianVarieties.PadicPeriodBound.JetGap.TateLine
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.RationalLattice

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundJetGap.Gap
open AbcFoundations HCone HeightLimitLattices PeriodBoundGradedLattices
open HeightLimitLattices.Gr FiniteLengthSystem Tower Tower.Sight Classical

section
variable (R : Type) [Fintype R] [DecidableEq R] (T : ℕ) {J : ℕ} {S : Type} [CommRing S]
abbrev W0 := Mon (R × (Unit ⊕ Empty)) T
abbrev W1 := Mon (R × (Empty ⊕ R)) T
abbrev TensorIndexType (J : ℕ) := Fin J → W0 R T × W1 R T
variable {R}
def tensorProductMatrix {W : Type} (t : Fin J → Matrix W W S) : Matrix (Fin J → W) (Fin J → W) S := fun x y => ∏ j, t j (x j) (y j)
variable {T}
def blockDegreePart (n : ℕ) (t : Matrix (W0 R T) (W0 R T) S) : Matrix (W0 R T × W1 R T) (W0 R T × W1 R T) S :=
  (Matrix.of fun d e => if d.1.degree / n = e.1.degree / n then t d e else 0) ⊗ₖ (1 : Matrix (W1 R T) (W1 R T) S)
variable (T) in
def tt (n : ℕ) (v : Fin J → R → S) : Matrix (TensorIndexType R T J) (TensorIndexType R T J) S :=
  tensorProductMatrix fun j => blockDegreePart (2 ^ (j : ℕ) * n) ((Aff.tr fun r (_ : Unit) => v j r).1.tau Empty T)
def dd (n : ℕ) (α : Fin J → W0 R T) : Matrix (TensorIndexType R T J) (TensorIndexType R T J) ℚ :=
  tensorProductMatrix fun j => blockDegreePart (2 ^ (j : ℕ) * n) fun d e => if e.1 = d.1 + (α j).1 then ∏ v, ((e.1 v).choose ((α j).1 v) : ℚ) else 0
def lft {G Γ W : Type} (e : G ≃ Γ × W) (t : Matrix W W S) : Matrix G G S := fun x y =>
  if (e x).1 = (e y).1 then t (e x).2 (e y).2 else 0
end
variable {A : Arith} {dg : Degree A}
structure GapParameters where
  J : ℕ → ℕ
  T : ℕ → ℕ
  a : ℕ → ℕ
  n : ℕ → ℕ
  t : ℕ → ℝ
structure Mod {R : Type} [Fintype R] [DecidableEq R] (r₀ : R) (w : GapParameters) (i : ℕ) {G Γ : Type} [Fintype G] [Nonempty G]
    (e : G ≃ Γ × TensorIndexType R (w.T i) (w.J i)) (ε φ : ℝ) (z : Fil (Tm A.toLeveledPartitionPartyModel G)) : Prop where
  low : ∀ α b, (z.step b ()).map (lft e (dd (w.n i) α)) ≤
    z.step (b - ∑ j : Fin (w.J i), (α j).1 (r₀, .inl ()) / (2 ^ (j : ℕ) * w.a i * √(w.t i))) ()
  far : φ ≤ dist ((mvV A.toLeveledPartitionPartyModel 1 (lft e (tt (w.T i) (w.n i) fun _ => Pi.single r₀ 1))).fil z) z
  tail : dist z (z.clip ε⁻¹.toNNReal) ≤ ε
end PeriodBoundJetGap.Gap

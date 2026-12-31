import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MeanValue.HermiteBound
import GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.GridBounds
import Mathlib.Topology.Algebra.Polynomial

namespace SteinbergRankThree.Coordinates.Many.Mean
open Polynomial Finset Filter Topology Half

variable [Datum] {D : ℕ} {Q : Cl[X]} {ρ : ℝ}

structure IsLemniscate (D : ℕ) (Q : Cl[X]) : Prop where
  degree : Q.natDegree < D
  zero : Q.eval 0 ≠ 0
  le {t : Cl} : ‖t‖ ^ D = ‖Q.eval t‖ → ‖t‖ ≤ 2

structure Points (D : ℕ) (Q : Cl[X]) (ρ A : ℝ) (t : ℕ → Fin D → Cl) : Prop extends IsLemniscate D Q where
  pos : 0 < ρ
  le_one : ρ ≤ 1
  one_le : 1 ≤ A
  flat_zero : Flat 0 ρ Q
  flat (i j) : Flat (t i j) ρ Q
  far (i j) : Flat (t i j) ρ X
  norm_eq (i j) : ‖t i j‖ ^ D = ‖Q.eval (t i j)‖
  fibre (i) : ∃ u : Cl, ‖u‖ = 1 ∧ ∀ a, a ^ D = u * Q.eval a → ∃ j, t i j = a
  hermite {n k : ℕ} {c : ℝ} {f : Cl[X]} : 0 ≤ c → f.natDegree < n * (k * D) →
    (∀ (i : Fin k) j, Jet (t i j) ρ n (c * ‖Q.eval (t i j)‖ ^ (k * n)) f) → ∀ n', Jet 0 ρ n' (c * A ^ n * ‖Q.eval 0‖ ^ (k * n)) f

end SteinbergRankThree.Coordinates.Many.Mean

import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Length.Defs
import GaussianModel.SteinbergRankThree.Coordinates.Interpolation.PolynomialSequences
import GaussianModel.SteinbergRankThree.Coordinates.Counts.Kernels
import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThinJets.BoxPolynomials

noncomputable section

namespace SteinbergRankThree.Coordinates.Many
open Filter Topology Maass Half Real Thin IsUltrametricDist
open Fintype (card)

variable [Datum] {σ : Scale}

structure IsFrame {ν : Type} (𝕜 : Coef) (B r : ℝ) (z : Fin 3 → Cl) (v : ν → Fin 3 → Cl) {m : ℕ} {w : ℝ}
    (u : ∀ i, Idx (fun _ : σ => m) w i → MvPolynomial ν Cl) : Prop where
  distorts : HasBoundedDistortion z B
  mem (l) : z l ∈ 𝕜
  mem_dir (k l) : v k l ∈ 𝕜
  norm_dir (k l) : ‖v k l‖ * r ≤ 1
  mem_coeff (i k e) : (u i k).coeff e ∈ 𝕜
  norm_eval (i k) {ε : ν → Cl} : (∀ j, ‖ε j‖ ≤ r) → ‖(u i k).eval ε‖ = ‖denominatorInv z m fun j => k j‖

section
variable {ν : Type} [Fintype ν] {𝕜 : Coef} {B r w : ℝ} {m : ℕ} {c : Cl} {z : Fin 3 → Cl} {v : ν → Fin 3 → Cl} {ε : ν → Cl}
  {u : ∀ i, Idx (fun _ : σ => m) w i → MvPolynomial ν Cl}

namespace Thin

structure Tiny (B r : ℝ) (m : ℕ) (c : Cl) : Prop where
  ne : c ≠ 0
  le_one : ‖c‖ ≤ 1
  le : ‖c‖ ≤ r
  level : ‖c‖ / r * ℓ ^ m ≤ 1
  lt : ‖c‖ / r * B < 1

def moved (z : Fin 3 → Cl) (v : ν → Fin 3 → Cl) (ε : ν → Cl) (l : Fin 3) : Cl := (moving z v l).eval ε

@[simp] theorem moved_zero : moved z v 0 = z := by ext; simp [moved, moving]

end Thin

end

end SteinbergRankThree.Coordinates.Many

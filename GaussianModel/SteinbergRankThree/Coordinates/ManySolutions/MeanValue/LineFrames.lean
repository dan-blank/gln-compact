import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MeanValue.LemniscateBound
import GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Nodes
import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThinJets.PolydiscFrame

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Mean
open Polynomial Finset Filter Half
open Maass (Scale)

variable [Datum] {σ : Scale} {α : Type} {z v : Fin 3 → Cl} {Q : Cl[X]} {W : Row → Cl[X]} {m D : ℕ} {w B r : ℝ} {e : σ → ℕ} {a : Cl} {𝕜 : Coef}

def line (z v : Fin 3 → Cl) (l : Fin 3) : Cl[X] := C (v l) * X + C (z l)

def factor (Q : Cl[X]) (W : Row → Cl[X]) (m e : ℕ) (k : Fin 3 → ℕ) : Cl[X] :=
  (∏ j, ∏ t ∈ range (k j), W (node m (k j) - node m t)) * Q ^ (e - ∑ j, k j)

end SteinbergRankThree.Coordinates.Many.Mean

import GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.UnramifiedMatrices

noncomputable section
namespace SteinbergRankThree.Gauss.Count.Points
open Matrix Polynomial Finset
open scoped MatrixGroups

variable {R S : Type} [CommRing R] [CommRing S] {g m n : Matrix (Fin 3) (Fin 3) R}

def powers (m : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R := .of fun i k => (m ^ k.1 *ᵥ v) i

def Cyclic (m : Matrix (Fin 3) (Fin 3) R) : Prop := ∀ v, (powers m v).det = 0 → v = 0

variable (p : ℕ) [Fact p.Prime]

end SteinbergRankThree.Gauss.Count.Points

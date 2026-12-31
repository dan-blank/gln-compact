import GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.TameLines
import GaussianModel.SteinbergRankThree.PadicHalfSpace.BuildingVertices
import GaussianModel.SteinbergRankThree.Lamination.Space
import GaussianModel.SteinbergRankThree.ArithmeticGroup.InvariantMean

noncomputable section
namespace SteinbergRankThree.Bundles
open Half Half.Vertex Lam Set MeasureTheory Function
open scoped MatrixGroups

variable [Datum] {P Λ H V : Type} [Leaf P] [Group Λ] [MulAction Λ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Λ H] [IsLamination P Λ H]
  {x x' : Map P Λ H Hs Γ G} {s : SL(3, ℚ_[ℓ])} {z : Hs}

structure IsSteinberg (f : Addrˣ → GL (Fin 3) ℚ_[ℓ] → ℝ) : Prop where
  continuous : Continuous fun x : Gt × _ => f x.1 x.2
  left (δ h s) : f (unitAddr δ * h) (unitMat δ * s) = f h s
  harmonic (h) : IsHarmonic (f h)

end SteinbergRankThree.Bundles

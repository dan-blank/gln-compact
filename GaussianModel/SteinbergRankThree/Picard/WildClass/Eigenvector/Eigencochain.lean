import GaussianModel.SteinbergRankThree.Picard.WildClass.Eigenvector.ClosedSpan
import GaussianModel.RankTwo.Automorphic.Vectors.Spectral.CompactOperators
import GaussianModel.SteinbergRankThree.ArithmeticGroup.StrongApproximation

noncomputable section

namespace SteinbergRankThree.Picard.Wild

open Filter Topology MeasureTheory InnerProductSpace BoundedContinuousFunction Descent.Representation

variable [Datum] {f : SteinbergForm}

namespace Eigen

variable {F : Fn}

open Classical in
def cochain (F : Fn) (h : Addrˣ) (s : GL (Fin 3) ℚ_[ℓ]) : ℝ := if m : h ∈ Gt then (F (⟨h, m⟩, s)).re else 0

@[simp] theorem cochain_val (g : Gt) (s) : cochain F g s = (F (g, s)).re := dite_eq_left g.2

end Eigen

end SteinbergRankThree.Picard.Wild

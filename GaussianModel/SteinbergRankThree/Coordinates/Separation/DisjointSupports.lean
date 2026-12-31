import GaussianModel.SteinbergRankThree.Coordinates.Counts.Mass
import GaussianModel.SteinbergRankThree.Coordinates.Counts.Equidistribution

namespace SteinbergRankThree.Coordinates.Separate
open Filter Topology MeasureTheory Set

variable [Datum] {A B : Addr → ℝ} {η : ℝ} {U V C : Set Addr}

def Misses (A B : Addr → ℝ) : Prop := ∀ u, 0 < A u → ¬0 < B u

structure Under (η : ℝ) (U : Set Addr) (A : Addr → ℝ) : Prop where
  thick : IsThickness A
  le (u) : 0 < A u → u ∈ U ∧ A u ≤ η

theorem Under.mono (a : Under η U A) (l : U ⊆ V) : Under η V A := ⟨a.1, fun u p => (a.2 u p).imp_left (l ·)⟩

end SteinbergRankThree.Coordinates.Separate

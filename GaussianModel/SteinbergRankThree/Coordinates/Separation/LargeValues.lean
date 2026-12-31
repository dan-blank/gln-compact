import GaussianModel.SteinbergRankThree.Coordinates.Separation.DisjointSupports
import GaussianModel.SteinbergRankThree.Coordinates.Counts.Main
import GaussianModel.SteinbergRankThree.Coordinates.Interpolation.PolynomialSequences
import GaussianModel.SteinbergRankThree.Coordinates.Values.InterpolationCost

namespace SteinbergRankThree.Coordinates.Separate
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic Set MeasureTheory

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {K : Lin} [Tensor K] [Complete K]
  (𝒜 : Adic σ F K) {z : Fin 3 → F} {B w w' η : ℝ} {A A' : Addr → ℝ} {M : Set (Mark F K)} {U : Set Addr}

variable (z w' η U) in
def Free : Prop := ∀ w > 0, ∀ M, IsProblem M → ∀ A A', Under η U A → Under η U A' → Misses A A' →
  count 𝒜 z w M - count 𝒜 z w (insert ⟨0, A, ⊥⟩ M) ≤
    count 𝒜 z (w + w') (insert ⟨0, A', ⊥⟩ M) - count 𝒜 z (w + w') (insert ⟨0, A, ⊥⟩ (insert ⟨0, A', ⊥⟩ M))

end SteinbergRankThree.Coordinates.Separate

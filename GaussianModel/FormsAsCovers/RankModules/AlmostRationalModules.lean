import GaussianModel.FormsAsCovers.RankModules.RationalFiltrations.BoundedDepth
import GaussianModel.FormsAsCovers.RankModules.NearlyInvariantSubobjects

noncomputable section
namespace FormsAsCovers.Labels
open CategoryTheory Limits RamanujanBound GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Filter Topology Chart
open FormsAsCovers.Tuples.Stable (exc_img_img_le)

variable {k V : Lin} [Ranked V] {θ : ℝ} {ℓ : k.Sub Unit → V.Sub Unit}

namespace NearMap

variable [Tensor k] [Complete k] [Products k] {ι : Type} {K : Kron k ι} {Y : k.Sub Unit}
  {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {J : Type} [Fintype J] {β γ ζ e : ℝ} {size : ℝ → ℕ} {W : Twists σ J β size} {M : D} {c : ℕ}

def _root_.FormsAsCovers.Labels.Formulas.all (N : D) : Formulas N := ⟨fun _ => _root_.True, ⊤, trivial, by simp, by simp, by simp⟩

end NearMap
end FormsAsCovers.Labels

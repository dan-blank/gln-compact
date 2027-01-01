import GaussianModel.FormsAsCovers.RankModules.Charts.Basic
import GaussianModel.FormsAsCovers.RankModules.Heart.Defs
import GaussianModel.FormsAsCovers.RankModules.Defs

noncomputable section
namespace FormsAsCovers.Labels
open CategoryTheory Limits RamanujanBound GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Filter
open GaussianFoundations.Galois (SitedFieldEmbedding)

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {J : Type} [Fintype J] {β : ℝ} {size : ℝ → ℕ}
  {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {ι : Type}

namespace Twists
variable (W : Twists σ J β size) {A : D} (M : D)

abbrev total : D := ⨁ fun a => (W.T a).obj M

def act {a b : J} (s : W.T a ⟶ W.T b) : W.total M ⟶ W.total M :=
  biproduct.π _ a ≫ s.app M ≫ biproduct.ι (fun a => (W.T a).obj M) b

variable {M}

def rows (f : A ⟶ M) : W.total A ⟶ W.total M := biproduct.map fun a => (W.T a).map f

end Twists

end FormsAsCovers.Labels

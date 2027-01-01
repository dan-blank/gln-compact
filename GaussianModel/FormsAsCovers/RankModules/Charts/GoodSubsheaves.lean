import GaussianModel.FormsAsCovers.RankModules.Charts.Defs
import GaussianModel.FormsAsCovers.RankModules.Charts.DefinableApproximation
import GaussianModel.FormsAsCovers.RankModules.Heart.RegularObjects

noncomputable section
namespace FormsAsCovers.Labels
open CategoryTheory Limits RamanujanBound GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Hall.Angles Filter Topology Chart
open FormsAsCovers.Tuples.Stable (exc_img_eq_exc_pre exc_img_img_le)

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {J : Type} [Fintype J] {β l c : ℝ} {size : ℝ → ℕ} {L : Lin} [Ranked L]
  {W : Twists σ J β size} {A B M : D} {a b : J} {I : Type} {𝒱 : Filter I}

namespace Twists

variable {S S' : Subring (End (W.total M))} {G G' : Set (W.Good M)}

variable {𝔽 : Formulas (W.total M)}

variable {Φ : LimChart (W.total M) L σ 𝒱} {Y : L.Sub Unit}

variable (Φ) in
def space (C : I → W.Good M) : L.Sub Unit := Φ.sub fun i => W.rows (C i).ι

variable (Φ) in
abbrev oper (s : I → (W.T a ⟶ W.T b)) : Op L := Φ.op fun i => W.act M (s i)

variable [𝒱.NeBot] (Φ) (reg : W.Regular M)
include reg

end Twists
end FormsAsCovers.Labels

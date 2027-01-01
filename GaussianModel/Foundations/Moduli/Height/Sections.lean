import GaussianModel.Foundations.Moduli.Height.Gauge
import GaussianModel.Foundations.Moduli.Subcurve.Swaps
import GaussianModel.Foundations.CurveSquare.Main

noncomputable section
namespace GaussianFoundations.Moduli.Height
open Lin.Sub Galois Topology Sheaf Rules Set MeasureTheory GaussianFoundations.Flow
open Filter (Tendsto atTop)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : L.Sub Unit} {φ ψ : line → ℝ} {h a b d δ : ℝ} {k : ℕ}

variable (c : SmoothCurve L)

structure Off (Z : L.Sub Unit) : Prop where
  alg : c.Alg Z
  bdl : Bdl Z
  on : On c.σ.sitesᶜ Z

variable {c} in
theorem Off.tr (o : Off c Z) (u) : Off c (c.tr u Z) := ⟨c.alg_tr u o.alg, (c.bundle_translate_and_height o.alg o.bdl u).1, c.on_tr u o.on⟩

end GaussianFoundations.Moduli.Height

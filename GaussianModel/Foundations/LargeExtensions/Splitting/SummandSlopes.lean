import GaussianModel.Foundations.LargeExtensions.Splitting.NearbyTilts
import GaussianModel.Foundations.LargeExtensions.Splitting.FreeObjectsToBundles

namespace GaussianFoundations.Splitting
open Lin.Sub Roots Topology MeasureTheory Set
open Filter hiding map comap
variable {L : Lin} [World L] {ι κ α : Type} [Finite ι] [Finite κ] {S : Set Site}

structure Tilt.Shared (t : Tilt (L.Sub ι)) (D : ι → L.Div) (c : Cut L) : Prop where
  splits : t.All c.Splits
  rk_eq (s) : rk (c.part (t.step D s)) = rk c.E * rk (t.step D s)

end GaussianFoundations.Splitting

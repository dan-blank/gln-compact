import GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.Main
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.TorusMonomials

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Far.Line.PrimeToPointPath
open Grand.Limit (Divisors)
open Wild.Base

variable {P P₀ E K Ψ : Type} [Divisors P] [Graph.Meets 1 P₀] [AddCommGroup E] [Module ℚ E] {X₀ : Summit.Model P₀ 2} {Y : X₀.Over} {b : Far.Scales.Band P} {Ω : Submodule ℚ E}
  {ord : E →+ P → ℝ} {val : E →+ P₀ → ℝ} {x : Bool → Far.Scales.Point b} (r : PrimeToPointPath Y Ω ord val x) [GaussianFoundations.Laurent.OpField K] [GaussianFoundations.Laurent.OpField Ψ] [Grand.Variety.Consts K Ψ]

abbrev pencils : Pencils Y := .of r.vol r.monomial (r.framed 0).2.fast <| r.meet.trans_eq <| by
  rw [(r.framed 0).1.poles, (r.framed 0).2.poles, mul_comm, mul_comm _ (Graph.cl r.g)]; exact congr($((r.shares 0).same) r.slow⁺)

end FormsAsCovers.Summit.Far.Line.PrimeToPointPath

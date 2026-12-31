import GaussianModel.FormsAsCovers.MainTheorem.Boundary.ImagesCokernels
import GaussianModel.FormsAsCovers.MainTheorem.Transport.FixedThickness
import GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Hecke
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Set Transport
open Grand.Limit (Divisors IsConvex)
variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {Y : X.Over} {h : Deg H} {ω : ℝ → ℝ} {C c m : ℝ} {E A : Y.Cx H}

theorem tendsto_modulus (l : Tendsto ω (𝓝[>] 0) (𝓝 0)) : Tendsto (fun x => ω x + x) (𝓝[>] 0) (𝓝 0) := by
  simpa using l.add (tendsto_id.mono_left nhdsWithin_le_nhds)

end FormsAsCovers.Summit.Hecke

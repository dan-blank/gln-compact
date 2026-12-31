import GaussianModel.SteinbergRankThree.Frames.Degrees.Tame
import GaussianModel.SteinbergRankThree.HodgeIndex.BrunnMinkowski.Main
import GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.StableHulls
import GaussianModel.SteinbergRankThree.Picard.Modules.Defs
import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.GrowthBounds

namespace SteinbergRankThree

open GaussianFoundations GaussianFoundations.Galois Maass Hodge Family Filter Topology

namespace Picard.Modules.Numbers

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {𝓕 : Family v.variety} {T : ℕ → Frame Ω G P} {β : Profile G} {L L' Y : ℕ → Sys Ω} {w r : ℝ}

variable (c : IsCell S β) (one : 1 ≤ w) (t : ∀ᶠ n in 𝓕.𝒰, T n ∈ v.frames ∧ (T n).width = w * 𝓕.unit n)
include c one t

theorem Single.fits : ∀ᶠ n in 𝓕.𝒰, v.tower.Fits (T n) (𝓕.unit n • β) := t.mono fun n t => by
  have u := 𝓕.unit_pos n
  refine ⟨t.1, ⟨v.subset t.1, (Divisor.tsupport_smul_subset ..).trans (c.small.trans interior_subset), ?_⟩, Level.bot_fixes, Divisor.area_pos.1 ?_⟩
  · rw [Divisor.peak_smul, max_eq_left u.le, t.2]; nlinarith [c.wide]
  · simpa [u.le, u] using Divisor.area_pos.2 c.ne_zero

theorem Single.width : ∀ᶠ n in 𝓕.𝒰, v.variety.Width (v.pad (T n) (𝓕.unit n • β)) (3 * w * 𝓕.unit n) := by
  filter_upwards [Single.fits c one t, t] with n f t
  rw [mul_assoc, ← t.2]; exact v.width_pad' f.mem f.fits f.ne_zero f.fixes

end Picard.Modules.Numbers

end SteinbergRankThree

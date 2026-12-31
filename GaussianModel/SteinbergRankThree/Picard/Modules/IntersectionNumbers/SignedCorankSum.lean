import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.CorankBounds

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Surface.Var Divisor Filter Topology MeasureTheory Numbers

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {𝓛 : LeafFamily v} {u : ℕ → ℝ} {β : Profile G} {p : Pair v u β} {d : ℕ} {q q' : ℝ} {Q Q' : ℕ → Set Site} {r r' : ℕ → ℕ → ℕ → Root Ω G P} {X : ℕ → Ω.Sub Unit}

theorem Numbers.IsCount.sub {F F' : ℕ → ℕ → ℝ} : IsCount d q F → IsCount d q F' → IsCount d q fun a b => F a b - F' a b
  | ⟨a, b, c, σ, h⟩, ⟨a', b', c', σ', k⟩ => ⟨a - a', b - b', c - c', σ - σ', fun _ _ x => by simp only [h _ _ x, k _ _ x]; ring⟩

variable [v.Pointed] {y y' : v.variety.Cl}

namespace Small

variable (s : Small y) (s' : Small y')

include s

theorem nef (a b) : Variety.Nef (mixed y a b) := (s.add.smul a.cast_nonneg).add (s.sub.smul b.cast_nonneg)

include s'

theorem jointVolume_eq (a b a' b' : ℕ) (g : G) : jointVolume (mixed y a b) (mixed y' a' b') g =
    ((a + b + a' + b') / 2) ^ 2 + (a - b) ^ 2 * (y ⬝ y) + (a' - b') ^ 2 * (y' ⬝ y') + 2 * (a - b) * (a' - b') * (y ⬝ v.shiftCl g y') := by
  have h : v.shiftCl g v.H = v.H := (Surface.Var.Map.cl_H ..).trans (one_smul ..)
  have k : v.H ⬝ v.shiftCl g y' = 0 := by rw [← h, dot_shiftCl, s'.prim]
  simp only [Surface.Var.jointVolume_eq, mixed, map_add, map_sub, map_smul, h, add_dot, dot_add, sub_dot, dot_sub, smul_dot, dot_smul, dot_comm _ v.H, s.prim,
    s'.prim, k, show v.H ⬝ v.H = 1 from v.tower.H_dot_H]
  ring

theorem continuous : Continuous fun g : G => y ⬝ v.shiftCl g y' := continuous_iff_continuousAt.2 fun g => Metric.tendsto_nhds.2 fun ε e => by
  filter_upwards [eventually_le_jointVolume (g := g) (s.nef 1 0) (s'.nef 1 0) (sub_lt_self _ e),
    eventually_le_jointVolume (g := g) (s.nef 1 0) (s'.nef 0 1) (sub_lt_self _ e)] with h a b
  simp only [s.jointVolume_eq s'] at a b
  push_cast at a b
  exact abs_lt.2 ⟨by linarith, by linarith⟩

end Small

end SteinbergRankThree.Picard.Modules

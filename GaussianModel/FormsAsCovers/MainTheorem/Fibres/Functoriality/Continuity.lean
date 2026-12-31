import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.UniformBound
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.FrameChange

namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Global NumberField Filter Topology Grand Grand.𝔸
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair IsGauss graph)
open FormsAsCovers.Summit.Exact (Pulls)
open scoped Matrix.Norms.Operator

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {f : Lattices n N → ℝ} {σ ε : ℝ}

variable [NeZero N]

variable [NeZero n]

theorem Falls.sub {g : Lattices n N → ℝ} {A B C e} (h : Falls f A e) (k : Falls g B e) (a : A ≤ C) (b : B ≤ C) : Falls (f - g) (2 * C) e := by
  refine ⟨by linarith [h.1], fun z ne => ?_⟩
  wlog l : |g z| ≤ |f z| generalizing f g A B
  · simpa only [Pi.sub_apply, abs_sub_comm] using this k h b a (sub_ne_zero.2 (sub_ne_zero.1 ne).symm) (le_of_not_ge l)
  refine (h.2 z fun o => ne (by simpa [o] using l)).imp fun y => .imp_right (.imp_right fun h => ?_)
  have := size_pos y.1
  grw [Pi.sub_apply, abs_sub, l]; linarith

theorem IsRapid.sub {g : Lattices n N → ℝ} (w : IsRapid f σ) (v : IsRapid g σ) : IsRapid (f - g) σ := by
  refine ⟨fun x m => ?_, (Function.support_sub ..).trans (Set.union_subset w.2 v.2), fun e => ⟨_, (w.3 e).choose_spec.sub (v.3 e).choose_spec le_sup_left le_sup_right⟩⟩
  obtain ⟨⟨A, h⟩, B, k⟩ := And.intro (w.1 x m) (v.1 x m)
  exact ⟨A + B, fun g g' a b p q => by have := k g' g b a q p; rw [norm_sub_rev] at this; simp only [Pi.sub_apply]; linarith [h g g' a b p q]⟩

end FormsAsCovers.Summit.Fibres

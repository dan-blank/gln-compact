import GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.Defs
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.Main

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Hodge
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology
open Grand.Limit (Divisors IsConvex majorant)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {K : ℝ}

theorem exists_deg (Y : X.Over) {H : (convex P).Convex} {q : Deg H} {D : P → ℝ} (c : IsConvex D) (l : IsConvex (q.1 - D)) :
    ∃ W : Deg H, W.1 = D ∧ Dom (Y.all.rich H) q W := by
  obtain ⟨k, x, y⟩ := q.2
  refine ⟨⟨D, k, ?_, ?_⟩, rfl, .of_nef c l⟩
  · convert add_mem (add_mem y l) (Divisors.add_mem c c) using 1; module
  · convert add_mem y l using 1; module

theorem IsScale.effective {ι : Type} {l : Filter ι} {Y : ι → X.Over} {H : ι → _} {q : ∀ i, Deg (H i)} {Z v : P → ℝ} (s : IsScale Y l q Z) (k : X.Negligible Z v)
    {θ : ℝ} (z : 0 < θ) : ∀ᶠ i in l, X.Effective (θ • (q i).1 - v) :=
  let ⟨_, big, grows⟩ := s.grows; let ⟨N, e⟩ := (k.scale big z).exists
  (grows N).mono fun _ le => e.mono (sub_le_sub_right (smul_le_smul_of_nonneg_left le z.le) _)

variable [NeZero d]

open Polytopes

variable {P₀ : Type} {n d₀ : ℕ} [Grand.HasField n] [NeZero n] [Graph.Meets d₀ P₀] {X₀ : Summit.Model P₀ (d₀ + 1)} {χ : P₀ → Grand.Chain n}
  (h : IsShtukas X₀ χ) (Θ : Thetas n) {π : (P₀ → ℝ) → P → ℝ} (f : X₀.Hom X π) {A : P₀ → ℝ} (cA : IsConvex A) {Z : P → ℝ} (Z0 : 0 ≤ Z)
  (base : X.Negligible Z (π (legs χ)))

include h f cA Z0 base

end FormsAsCovers.Summit.Robustness.Hodge

import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.RankAgreement

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Strong
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Filter Topology Set
open Transport hiding along
open Robustness.Hodge (Under HasDeepSizeBound thinOf)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Tests.Space (polar)
open FormsAsCovers.Tests.Filtration (of_mem)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {R : Type} [Ring R] [BigLength R] {E F : (Y.all.axes H).Mod R}
  {b g h h' k : Deg H} {a c m r K : ℝ} {ω : ℝ → ℝ} [NeZero d] {η ε w : ℝ} {U : P → ℝ} {𝒯 : Deg H → Set (Test H)}
open FormsAsCovers.Summit.Generic (Casts NearCommonModule window reach)
open Robustness.Hodge (gaugeOf thin_le_thinOf)
open scoped NNReal

structure Reads (h : Deg H) (V : GrMod (Y.all.deg H) (ModuleCat.{0} R)) (Q : (Y.all.axes H).Mod R) (η : ℝ) : Prop where
  near : ∃ M, Casts V ((Frame.rowModuleFunctor _ _).obj M) (bare Y H) h (reach d) η ∧ NearCommonModule (bare Y H) h (reach d) M (Language.Thick.coh 0 Q) η
  regular : ∀ n ∈ Finset.Icc 1 (reach d), Frame.irreg Q (n • h) ≤ η

def SameRanks {S : Type} [Ring S] [BigLength S] (h : Deg H) (V : GrMod (Y.all.deg H) (ModuleCat.{0} R)) (W : GrMod (Y.all.deg H) (ModuleCat.{0} S)) : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] (a : α → window (bare Y H) h (reach d)) (b : β → window (bare Y H) h (reach d)) (s : α → β → _), (∀ i j, s i j ∈ Y.all.deg H (b j - a i)) →
    Grand.ParametrisedFamilies.gauge R (Generic.matrix V (a ·) (b ·) s).range ⊥ = Grand.ParametrisedFamilies.gauge S (Generic.matrix W (a ·) (b ·) s).range ⊥

variable (Y H) in
structure Side where
  R : Type
  [ring : Ring R]
  [algebra : Algebra ℚ R]
  [big : BigLength R]
  Q : (Y.all.axes H).Mod R
  V : GrMod (Y.all.deg H) (ModuleCat.{0} R)

attribute [instance] Side.ring Side.algebra Side.big

variable (norm : HasNorm X 𝒯 U ∅ b a) (a0 : 0 < a) (nb : IsConvex b.1) (r0 : 0 < r) (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (η0 : 0 ≤ η) (ε0 : 0 < ε)

omit [NeZero d] in
include nb r0 in
theorem nef_round {N : ℝ} (p : 0 ≤ N) : r • (polar H + N • b) ∈ (Y.all.rich H).nef :=
  (Y.all.rich H).nef.smul_mem r0.le (add_mem (by exact H.2) ((Y.all.rich H).nef.smul_mem (x := b) p nb))

include norm a0 nb r0 lim η0 ε0

end FormsAsCovers.Summit.Strong

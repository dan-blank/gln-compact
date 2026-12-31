import GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.Defs
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Moduli.UniformOverCells

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Inner
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Maass Summit.Prime.Strong Set
open Robustness.Covers (Cvx)
variable {B : Ground} {P ν : Type} [Limit.Divisors P] {d m : ℕ} {X : Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {h : B.SplitsAt tripleUltrafilter} {f : Y.C →ₒ B.E}
  {G Z Ψ : Deg H} {𝓩 : Set (Deg H)} {V θ ε ω : ℝ}

def Under (G Z a : Deg H) : Prop := ∃ t ≥ (0 : ℝ), Cvx (a - t • Z) ∧ Cvx (G - (a - t • Z))

variable (h f G 𝓩 V θ ε) in
structure IsThin (R : Inner Y H A) (L : B.Cell tripleUltrafilter → ℕ → Deg H → Deg H → ℝ → Prop) : Prop where
  source : R.Source h f L
  size : ∀ Z ∈ 𝓩, ∀ a, Under G Z a → R.length a ≤ V ∧ R.n a ≤ V + 1
  thin : ∀ᶠ m : ℕ in atTop, ∀ Z ∈ 𝓩, ∀ a, Under G Z a → ∀ v, Cvx v → Cvx (θ • (G + m • Z) - v) →
    R.length (a + v) ≤ R.length a + ε ∧ ∀ {c : B.Cell tripleUltrafilter} (U : c.Cover), L U.cell m a v ε

variable (h f G 𝓩) in
def AreThin (R : ν → Inner Y H A) : Prop := ∃ V > 0, ∀ ε > 0, ∃ θ > 0, ∀ i, ∃ L, (R i).IsThin h f G 𝓩 V θ ε L

theorem IsThin.mono {R : Inner Y H A} {L V' θ'} (k : R.IsThin h f G 𝓩 V θ ε L) (cG : Cvx G) (cZ : ∀ Z ∈ 𝓩, Cvx Z) (x : V ≤ V') (y : θ' ≤ θ) : R.IsThin h f G 𝓩 V' θ' ε L :=
  ⟨k.1, fun Z i a u => (k.2 Z i a u).imp x.trans' (add_le_add x le_rfl).trans', k.3.mono fun m k Z i a u v c l =>
    k Z i a u v c (l.add ((cG.add ((cZ Z i).smul m.cast_nonneg)).smul (sub_nonneg.2 y))).congr⟩

namespace AreThin
variable {R : ν → Inner Y H A} (k : AreThin h f G 𝓩 R) (consts : ∀ x, f x ∈ B.consts) (cG : Cvx G) (cZ : ∀ Z ∈ 𝓩, Cvx Z)
include k

theorem exists_dim : ∃ V > 0, ∀ i, ∀ Z ∈ 𝓩, ∀ a, Weak.ample H a → Under G Z a → ∀ c (O : CellChoice f c) m, (((R i).rows h c m).map (O.φ m)).dim a ≤ V :=
  k.imp fun _ => .imp_right fun k i Z base a g low c _ m => let ⟨_, _, k⟩ := k 1 one_pos
    ((Weak.Action.rk_map ..).trans ((R i).dim_rows h c m g)).trans_le ((k i).choose_spec.size Z base a low).1

include consts cG cZ

theorem eventually_kernels (r : ℝ) (ω0 : 0 < ω) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ i, ∀ᶠ m : ℕ in atTop, ∀ (c : B.Cell tripleUltrafilter) (O : CellChoice f c), c.Within r → ∀ Z ∈ 𝓩, ∀ a, Weak.ample H a →
    Under G Z a → (((R i).rows h c m).map (O.φ m)).Kernels a (θ • (G + m • Z)) ω := by
  obtain ⟨⟨ε, ε0, lt⟩, V, -, k⟩ := And.intro (exists_pos_mul_lt ω0 ((r + 1) * 4)) k
  obtain ⟨ρ, ρ0, k⟩ := k ε ε0
  filter_upwards [Ioc_mem_nhdsGT ρ0] with θ ⟨θ0, le⟩ i
  obtain ⟨L, S, -, thin⟩ := k i
  filter_upwards [thin] with m thin c O within Z base a g low s sec unit
  obtain ⟨n, few, covered⟩ := within.1
  obtain ⟨U, count⟩ := Ground.Cell.exists_cover covered
  have cp : Cvx (G + m • Z) := (cG.add ((cZ Z base).smul m.cast_nonneg)).congr
  obtain ⟨grow, thin⟩ := thin Z base a low _ (cp.smul θ0.le) (cp.smul (sub_nonneg.2 le)).congr
  let _ := O.consts m
  have := (S.cut U (O.plain_of consts U m)).2.snd.2 g (cp.smul θ0.le) (thin U) ε0.le |>.2 grow s sec unit
  exact (Weak.Action.rk_map ..).trans_le (this.trans (add_le_add (Weak.Action.rk_map ..).ge (by grw [count, Nat.cast_succ, few]; linarith only [lt])))

end AreThin

end FormsAsCovers.Summit.Prime.Inner

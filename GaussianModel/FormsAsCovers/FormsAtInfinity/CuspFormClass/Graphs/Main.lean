import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.SumOnComplexes
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Main

namespace FormsAsCovers.Infinity.True

open Filter Topology NumberField Near.Arch
open Grand (HasField Fld frank fdeg)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (IsDivisor IsGauss Pair)
open FormsAsCovers.Infinity.Norm (Setup)
open Near.Copy (IsWhole Parts IsBases push)
open Tests.Global (mark span frames)
open Polar (large)
open scoped ContDiff Classical

variable {P Q : Type} {Y : Tests.Space P} {k : ℕ} {y₀ η : ℝ} {z τ σ V W : P → ℝ}

theorem IsSlender.widen {At : P → Point k → Prop} (h : IsSlender At z τ V W y₀ η) (n : 0 ≤ z) (le : τ ≤ σ) : IsSlender At z σ V W y₀ η :=
  let ⟨C, wide⟩ := h.wide
  ⟨h.le, h.depth.trans le, ⟨|C|, fun p x a b c on => (wide p x a b c on).imp_right <| .imp_right <| le_trans <| by
    have : 0 ≤ z p := n p; have := on.trans_le (h.depth p)
    rw [neg_mul, neg_mul]; gcongr; exacts [le_abs_self _, le p]⟩, h.near⟩

variable [Divisors P] [Divisors Q] {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] (pr : P → Pair n) (K : Patch.Complexify n k)

def Single.HasDet (y₀ : ℝ) (p : P) (d : ℂ) (t : ℝ) : Prop :=
  d ≠ 0 ∧ t < y₀ ∧ ∃ x, (∃ κ, Polar.HasLabel K (Tube.view (pr p).chain 1) κ x) ∧ d = detAt x ∧ t = ‖yAt x‖

structure Single.IsStrip (E : P → ℝ) (b : ℂ) (S : P → ℝ) : Prop where
  divisor : IsDivisor S
  le (p : P) : S p ≤ E p - 2 * (pr p).chain.z
  base {p q : P} : (pr p).det = (pr q).det → E p = E q → S p = S q
  pos : ∀ᶠ r in 𝓝[>] 0, ∀ p κ x, Polar.HasLabel K (Tube.view (pr p).chain 1) κ x → ‖detAt x - b‖ < r → ‖yAt x‖ < r → (pr p).chain.z / r < E p → 0 < S p

variable {pr K}

theorem Single.IsStrip.inf {E b S S'} (h : IsStrip pr K E b S) (l : IsStrip pr K E b S') : IsStrip pr K E b (S ⊓ S') :=
  ⟨h.1.min l.1, fun p => min_le_of_left_le (h.2 p), fun a b => congrArg₂ min (h.3 a b) (l.3 a b),
    (h.4.and l.4).mono fun _ k p κ x a b c d => lt_min (k.1 p κ x a b c d) (k.2 p κ x a b c d)⟩

variable [IsGauss (Fld n)] [NeZero n] {S : Set P} {φ : P → Q} {c : Q → _}

end FormsAsCovers.Infinity.True

import GaussianModel.Arakelov.Digits.NarrowBundles
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace Arakelov.Digit
open Finset Filter Topology Matrix RamanujanBound RamanujanBound.Variety
open Fintype (card)
open MvPowerSeries (C monomial)
variable {R I : Type} [CommRing R] {d : ℕ} {u : I → ℕ}

theorem Admits.range {t : I → ℕ} {f : I → ℕ → Series d R} (s : Short u t) (h : Admits (I := Σ i, Fin (t i)) (u ·.1) fun p => f p.1 p.2) : Admits u fun i => ∑ j ∈ range (t i), f i j :=
  have : CardHasFewDigits u (Fin <| t ·) := ⟨by simpa using s.hasFewDigits_of_short⟩
  (Admits.sum (f := fun i (j : Fin (t i)) => f i j) h).congr fun _ => (sum_range _).symm

namespace Shift
variable (T : Shift R d)

def binomial (n t : ℕ) (r : R) : Series d R := ∑ j ∈ range t, (T.θ r - C r) ^ j * C (r ^ (t - j) * n.choose j)

theorem cut_binomial {n t} (l : t ≤ n) (r) : cut t (C r ^ (n - t) * T.binomial n t r) = cut t (T.θ r ^ n) := by
  rw [← sub_add_cancel (T.θ r) (C r), add_pow, ← sum_range_add_sum_Ico _ (l.trans n.le_succ), map_add, (cut_eq_zero (f := ∑ j ∈ Ico t _, _)).2, add_zero, binomial, mul_sum]
  · exact congrArg _ (sum_congr rfl fun j m => by rw [← Nat.sub_add_sub_cancel l (mem_range.1 m).le]; simp; ring)
  · exact sum_mem fun j m => Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (high_anti (mem_Ico.1 m).1 (high_pow (Ideal.pow_mem_pow (by simp [mem_high_one, T.const]) j))))

end Shift

namespace Setup
variable {k : Type} [CommRing k] {X : Variety k} [e : Standard X] [base : Base X d] {S : Setup d X} {b c g w : X.G}

def Count.line (ν : S.Count) (g : X.G) : ℝ := ν.val 0 fun n => ⟨(⊤ : S.𝒜.Sub Unit), (n : ℕ) • g⟩

def Count.jets (ν : S.Count) (t : ℕ+ → ℕ) (a b : ℕ+ → X.G) : ℝ :=
  ν.val d (fun n => ⟨S.near (V := Unit) (t n) (a n) ⊤, b n⟩) - ν.val d fun n => ⟨S.near (V := Unit) (t n) (a n) ⊥, b n⟩

end Setup
end Arakelov.Digit

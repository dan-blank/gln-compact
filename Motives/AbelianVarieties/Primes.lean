import Mathlib

noncomputable section
namespace AbelianMotives
open Filter Topology Set

def logPrime (p : Nat.Primes) : ℝ := Real.log p.val

def pWeight (p : Nat.Primes) : ℝ := logPrime p / p.val

theorem logPrime_pos (p : Nat.Primes) : 0 < logPrime p := p.2.log_pos

theorem exp_logPrime (p : Nat.Primes) : Real.exp (logPrime p) = p.val := Real.exp_log (Nat.cast_pos.2 p.2.pos)

theorem tendsto_logPrime : Tendsto logPrime cofinite atTop :=
  Real.tendsto_log_atTop.comp <| tendsto_natCast_atTop_atTop.comp <|
    Nat.cofinite_eq_atTop ▸ Subtype.val_injective.tendsto_cofinite

theorem finite_logPrime_le (b : ℝ) : {p | logPrime p ≤ b}.Finite := by
  simpa using eventually_cofinite.1 (tendsto_logPrime.eventually_gt_atTop b)

open Classical in
def logWindow (x : ℝ) (s : Set ℝ) : Finset Nat.Primes :=
  if h : {p | logPrime p - x ∈ s}.Finite then h.toFinset else ∅

theorem mem_logWindow {x : ℝ} {s : Set ℝ} (hs : BddAbove s) {p : Nat.Primes} : p ∈ logWindow x s ↔ logPrime p - x ∈ s := by
  obtain ⟨b, hb⟩ := hs
  have : {p | logPrime p - x ∈ s}.Finite :=
    (finite_logPrime_le (b + x)).subset fun p h => sub_le_iff_le_add.1 (hb h)
  simp [logWindow, this]

def LogDensity (w : Nat.Primes → ℝ) (d : ℝ) : Prop := ∀ ⦃a b : ℝ⦄ ⦃s : Set ℝ⦄, a ≤ b → Ioo a b ⊆ s → s ⊆ Icc a b →
  Tendsto (fun x => ∑ p ∈ logWindow x s, w p) atTop (𝓝 ((b - a) * d))

end AbelianMotives

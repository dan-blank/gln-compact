module

public import AbcConjecture.Foundations.Places.FiltrationHeights
import AbcConjecture.Foundations.Places.FiberBounds.SectionHeight.Excess

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace Arith
variable {A : Arith} {k : ℕ}
theorem word_Gam (E : HarderNarasimhan.Data A.M k) (h : ∀ v, A.Fin' (E.z v)) (e : ℕ) : A.Word (E.Gam e) :=
  (E.word_hFam (fun v => (h v).2) e e).2
theorem fin_h_fib (E : HarderNarasimhan.Data A.M k) (h : ∀ v, A.Fin' (E.z v)) {p : ℚ × ℚ} (hp : p ≠ 0) :
    A.Fin' ((E.h A.mass).fib p) := by
  refine ⟨(E.finite_range_hnCurve_step.image (·.fib p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [E.hnCurve_fiber_step, E.labelWordSubbundle_fib _ hp]
  exact word_map _ (E.word_hFam (fun v => (h v).2) _ _).1
theorem fin_fib (E : HarderNarasimhan.Data A.M k) (h : ∀ v, A.Fin' (E.z v)) (p : ℚ × ℚ) : A.Fin' (E.fib p) := by
  by_cases hp : E.Off p
  · exact E.hnCurve_fiber_of_off hp ▸ fin_h_fib E h hp.1
  · rw [HarderNarasimhan.Data.fib, dite_eq_right hp]
    exact Fin'.zero
theorem IntegerNodeData.exists_isRed (E : IntegerNodeData A k) (P : Nat.Primes)
    (h : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ E.gz v 0 0 * E.gz w 0 1 - E.gz v 0 1 * E.gz w 0 0) :
    ∃ E', E.IsRed P E' := by
  refine ⟨⟨fun v => intCastMatrix₂ _ (E.gz v), fun v => ?_, fun v w hvw e => h hvw ?_, fun v => A.reduceFiltration P (E.z v), E.R,
    fun v => isIntegerLabel_reduceFil P (E.int v)⟩, fun _ => rfl, fun _ => rfl, rfl⟩
  · rw [← Int.cast_det, E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (Kbar P)]
    push_cast
    exact sub_eq_zero.2 e
theorem red_Gam_le (E : IntegerNodeData A k) (P : Nat.Primes) (E' : HarderNarasimhan.Data (A.res P).M k) (h : E.IsRed P E') (e : ℕ) :
    A.red P (E.Gam e) ≤ E'.Gam e := SectionHeight.red_Gam_le E h e
end Arith

namespace Degree
open Arith
variable {A : Arith} (d : Degree A) (C : ℝ)

def GamLaw : Prop := ∀ {k} (E : IntegerNodeData A k) (ν : Twist A) (e : ℕ), 2 * E.RR ≤ e →
  ∑ v, -d.Dnu ν (E.z v) - C * e ^ 2 * Real.log (2 * E.H * e) ≤ d.degTw ν (E.Gam e)
def GamRedLaw : Prop := ∀ {k} (E : IntegerNodeData A k) (e : ℕ), e ≤ 2 * E.RR + 1 → 1 ≤ E.RR →
  ∑ v, -d.D (E.z v) - C * E.RR ^ 2 * Real.log (2 * E.H * E.RR) ≤ d.deg (E.Gam e) ∧
  ∃ δ : Nat.Primes → ℝ, (∀ P, 0 ≤ δ P) ∧
    (∀ s : Finset Nat.Primes, ∑ P ∈ s, δ P * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.RR ^ 2 * Real.log (2 * E.H * E.RR)) ∧
    ∀ P (E' : HarderNarasimhan.Data (A.res P).M k), E.IsRed P E' → FiniteLengthSystem.lg (E'.Gam e) - FiniteLengthSystem.lg (E.Gam e) ≤ δ P

end Degree
end AbcFoundations

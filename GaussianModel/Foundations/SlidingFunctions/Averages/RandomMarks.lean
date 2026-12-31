import GaussianModel.Foundations.SlidingFunctions.Averages.Main

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Averages
open GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory ProbabilityTheory Set Real
open Integers (PrimePlace)
variable {L : Lin} [World L] {Z : Flow} {Ω Ω' X X' ι : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X] [MeasurableSpace X']
  {κ : Z → ℝ} {m : X → Z → L.SubspaceFlag}

structure RandomMarks (κ : Z → ℝ) (m : X → Z → L.SubspaceFlag) : Prop where
  confined : Confined κ
  measurable : SqMeasurable fun x : X × Z => m x.1 x.2
  le (x ζ) : ‖m x ζ‖ ≤ κ ζ

namespace RandomMarks
variable (h : RandomMarks κ m)
include h

theorem comp {g : Ω → X} (k : Measurable g) : RandomMarks κ fun x => m (g x) := ⟨h.1, h.2.comp (k.prodMap measurable_id), fun _ => h.3 _⟩
theorem bddFlags : BddFlags fun x : X × Z => m x.1 x.2 := .of_le h.2 (fun _ => h.3 ..) (h.1.1.comp measurable_snd)

theorem marked (x) : Marked (m x) := ⟨(h.bddFlags.comp (measurable_prodMk_left (x := x)) :),
  h.1.2.imp fun _ l ζ n => l ζ fun e => n (Flag.norm_eq_zero.1 (le_antisymm (e ▸ h.le x ζ) (by simp)))⟩

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : Frobenius D Z) (t : ℝ) (z : Z) {y : X → L.SubspaceFlag}

theorem avg : BddFlags fun x => T.avg (m x) t z := ⟨T.sqMeasurable_avg h.2 h.marked measurable_const measurable_const, _,
  fun x => (T.norm_avg_le (h.marked x) t z).trans (T.total_mono (h.marked x).norm h.1 (h.le x) z)⟩

end RandomMarks

variable [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {part : Z → ι}

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : Frobenius D Z) (t : ℝ) (z : Z) {μ : Measure Ω} {μ' : Measure Ω'}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {τ : ι → Ω → X} {ε : ℝ} (h : RandomMarks κ m) (p : Measurable part) (k : ∀ i, Measurable (τ i))
  (ind : iIndepFun τ μ) (small : ∀ i, T.total ((part ⁻¹' {i}).indicator κ) z ≤ ε)
include h p k ind small

end GaussianFoundations.SlidingFunctions.Averages

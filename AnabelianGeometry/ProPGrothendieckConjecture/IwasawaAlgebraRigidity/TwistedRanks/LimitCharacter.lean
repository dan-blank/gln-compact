import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CoreData
import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.DivisibleClassesStatements
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.CyclotomicFrobenius
import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Reciprocity

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.RestrictedRamification ProPGrothendieck.RestrictedRamification.B
variable {p : ℕ} [hp : Fact p.Prime]
theorem a2_z (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
theorem a2_ball (j : ℕ) (y : ℤ_[p]) : {x : ℤ_[p] | (p : ℤ_[p]) ^ j ∣ x - y} = Metric.closedBall y ((p : ℝ) ^ (-j : ℤ)) := Set.ext fun x => by
  rw [mem_closedBall_iff_norm, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]; rfl
theorem a2_op (j : ℕ) : IsOpen {x : ℤ_[p] | (p : ℤ_[p]) ^ j ∣ x} := by
  have := a2_ball j (0 : ℤ_[p])
  simp only [sub_zero] at this
  exact this ▸ IsUltrametricDist.isOpen_closedBall _ (zpow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen

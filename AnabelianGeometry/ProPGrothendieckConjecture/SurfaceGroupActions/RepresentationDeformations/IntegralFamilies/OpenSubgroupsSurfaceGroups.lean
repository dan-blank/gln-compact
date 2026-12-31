import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.IntegralSeries
import AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SurfaceOpenSubgroups
import AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SchreierFormula
import AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.Assembly

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.M
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
variable {p : ℕ} [Fact p.Prime]
theorem dl_map_coe_subgroup {Q A : Type} [Group Q] [AddGroup A] (V : Subgroup Q) (f : Q → A) (l : List V) : (∀ y : V, IteratedDifference₂ (l.map (↑)) f y = IteratedDifference₂ l (fun v => f v) y) ∧
    ((∀ x ∉ V, f x = 0) → ∀ x ∉ V, IteratedDifference₂ (l.map (↑)) f x = 0) := by
  induction l with
  | nil => exact ⟨fun _ => rfl, id⟩
  | cons a l h => exact ⟨fun y => congrArg₂ (· - ·) (h.1 (a * y)) (h.1 y), fun u x n =>
      sub_eq_zero.2 ((h.2 u _ fun m => n ((V.mul_mem_cancel_left a.2).1 m)).trans (h.2 u x n).symm)⟩
theorem finsupp_sum_mul_leibniz_of_mem_span {V C : Type} [Field C] (l : V →₀ C) (o : V) {S : Set (V → C)} (h : ∀ f k, f ∈ S → k ∈ S → (l.sum fun y x => x * (f y * k y)) = (l.sum fun y x => x * f y) * k o + f o * l.sum fun y x => x * k y)
    {f k} (a : f ∈ Submodule.span C S) (b : k ∈ Submodule.span C S) : (l.sum fun y x => x * (f y * k y)) = (l.sum fun y x => x * f y) * k o + f o * l.sum fun y x => x * k y := by
  refine Submodule.span_induction₂ (p := fun f k _ _ => (l.sum fun y x => x * (f y * k y)) = (l.sum fun y x => x * f y) * k o + f o * l.sum fun y x => x * k y)
    h (by simp) (by simp) (fun _ _ _ _ _ _ x y => ?_) (fun _ _ _ _ _ _ x y => ?_) (fun r _ _ _ _ x => ?_) (fun r _ _ _ _ x => ?_) a b
  · simp only [Pi.add_apply, add_mul, mul_add, Finsupp.sum_add]; linear_combination x + y
  · simp only [Pi.add_apply, mul_add, Finsupp.sum_add, x, y]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm _ r, ← Finsupp.mul_sum, x]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, ← Finsupp.mul_sum, x]; ring
end ProPGrothendieck.SurfaceGroupOuterActions.M

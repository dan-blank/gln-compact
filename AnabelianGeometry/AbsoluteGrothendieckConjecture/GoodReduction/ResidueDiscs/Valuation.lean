import AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Main

namespace AbsoluteGrothendieck.GoodReductionLogForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord Dv)
noncomputable section
section Val
variable {k : Type} [Field k] {F : Type} [Field F] [Algebra k F] {Q : Place k F}

theorem disc_vc (Q : Place k F) {c : k} (h : Q.1.valuation (algebraMap k F c) < 1) : c = 0 := by
  by_contra hc
  have h1 : Q.1.valuation (algebraMap k F c⁻¹) ≤ 1 := (Q.1.valuation_le_one_iff _).mpr (Q.2.1 _)
  have h2 := mul_lt_one_of_lt_of_le h h1
  rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one] at h2
  exact lt_irrefl _ h2

theorem mem_place_of_val₃ {f : F} {b : k} (h : Val Q f b) : f ∈ Q.1 := by
  have h1 := add_mem ((Q.1.valuation_le_one_iff _).mp (le_of_lt h)) (Q.2.1 b)
  rwa [sub_add_cancel] at h1

theorem val_at_place_unique {f : F} {b c : k} (h : Val Q f b) (h' : Val Q f c) : b = c := by
  have h1 := Valuation.map_sub_lt _ h' h
  rw [sub_sub_sub_cancel_left, ← map_sub] at h1
  exact sub_eq_zero.mp (disc_vc Q h1)

theorem val_at_place_algebraMap (Q : Place k F) (c : k) : Val Q (algebraMap k F c) c := by simp [Val]

theorem disc_vadd {f g : F} {b c : k} (h : Val Q f b) (h' : Val Q g c) : Val Q (f + g) (b + c) := by
  have h1 := Valuation.map_add_lt _ h h'
  unfold Val
  convert h1 using 2
  rw [map_add]; ring

theorem val_mul_at_place {f g : F} {b c : k} (h : Val Q f b) (h' : Val Q g c) : Val Q (f * g) (b * c) := by
  have h1 := mul_lt_one_of_lt_of_le h ((Q.1.valuation_le_one_iff _).mpr (mem_place_of_val₃ h'))
  have h2 := mul_lt_one_of_lt_of_le h' ((Q.1.valuation_le_one_iff _).mpr (Q.2.1 b))
  rw [← map_mul] at h1 h2
  have h3 := Valuation.map_add_lt _ h1 h2
  unfold Val
  convert h3 using 2
  rw [map_mul]; ring

theorem val_pow_at_place {f : F} {b : k} (h : Val Q f b) (n : ℕ) : Val Q (f ^ n) (b ^ n) := by
  induction n with
  | zero => simp [Val]
  | succ n ih => rw [pow_succ, pow_succ]; exact val_mul_at_place ih h
end Val

end
end AbsoluteGrothendieck.GoodReductionLogForms

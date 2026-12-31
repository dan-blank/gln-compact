import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
theorem val_pow_card_sub_prod_le {F I : Type} [Field F] {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v) {r : ℝ} (r0 : 0 ≤ r) (s : Finset I) {f : F} {g : I → F} (h : v f ≤ 1) (h' : ∀ i, v (g i) ≤ 1) (e : ∀ i, v (f - g i) ≤ r) :
    v (f ^ s.card - ∏ i ∈ s, g i) ≤ r := by
  induction s using Finset.cons_induction with
  | empty => simpa using r0
  | cons a s ha ih => rw [Finset.card_cons, Finset.prod_cons, pow_succ, mul_comm (g a)]; exact val_mul_sub_mul_le hv ih (e a) (st_p1 h _) (h' a)
end ProPGrothendieck.CurveTowers.C

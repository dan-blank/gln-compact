import AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.PlaceTransport.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Divisor

namespace AbsoluteGrothendieck.GoodReductionLogForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord Dv)
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {X : Cv k} {P : Place k X.F} {f g : X.F} {a b : k}

theorem kap_uniq (ha : Val P f a) (hb : Val P f b) : a = b := by
  by_contra hne
  have h1 := ClassGroupPTorsion.C.places_val_const P (sub_ne_zero.mpr hne)
  have h2 : P.1.valuation ((f - algebraMap k X.F b) + -(f - algebraMap k X.F a)) < 1 :=
    Valuation.map_add_lt _ hb (by rw [Valuation.map_neg]; exact ha)
  rw [show (f - algebraMap k X.F b) + -(f - algebraMap k X.F a) = algebraMap k X.F (a - b) by
    rw [map_sub]; ring, h1] at h2
  exact lt_irrefl _ h2

theorem kap_cst (P : Place k X.F) (c : k) : Val P (algebraMap k X.F c) c := by
  unfold Val
  rw [sub_self, map_zero]
  exact zero_lt_one

theorem kap_mul (ha : Val P f a) (hb : Val P g b) : Val P (f * g) (a * b) := by
  have hc : ∀ c : k, P.1.valuation (algebraMap k X.F c) ≤ 1 := fun c => (P.1.valuation_le_one_iff _).mpr (P.2.1 c)
  have hf : P.1.valuation f ≤ 1 := by
    rw [← sub_add_cancel f (algebraMap k X.F a)]
    exact Valuation.map_add_le _ (le_of_lt ha) (hc a)
  unfold Val
  rw [show f * g - algebraMap k X.F (a * b) = f * (g - algebraMap k X.F b) +
    algebraMap k X.F b * (f - algebraMap k X.F a) by rw [map_mul]; ring]
  refine Valuation.map_add_lt _ ?_ ?_ <;> rw [map_mul]
  · exact lt_of_le_of_lt (mul_le_of_le_one_left' hf) hb
  · exact lt_of_le_of_lt (mul_le_of_le_one_left' (hc b)) ha

theorem kap_ord (ha : Val P f a) (h0 : a ≠ 0) : f ≠ 0 ∧ ord P f = 0 := by
  have h1 := ClassGroupPTorsion.C.places_val_const P h0
  have h2 : P.1.valuation f = 1 := by
    rw [← sub_add_cancel f (algebraMap k X.F a), Valuation.map_add_eq_of_lt_right _ (h1 ▸ ha), h1]
  obtain ⟨t, ht⟩ := ClassGroupPTorsion.C.exists_isUnif_thm P
  exact ⟨fun e => by simp [e] at h2, ClassGroupPTorsion.C.ord_eq_of_val P ht (by rw [h2, zpow_zero])⟩

end
end AbsoluteGrothendieck.GoodReductionLogForms

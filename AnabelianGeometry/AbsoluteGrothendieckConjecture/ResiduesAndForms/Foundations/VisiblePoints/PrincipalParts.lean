import AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.PrincipalParts
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.RationalPointResidues

open Polynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

variable {k₀ : Type} [Field k₀]

section Res

variable [CharZero k₀]

theorem res_X_sub_C_algebraMap_polynomial (a : k₀) (P : k₀[X]) :
    AbsoluteGrothendieck.ResiduesAndForms.C.Res.res (X - C a) (algebraMap k₀[X] (RatFunc k₀) P) = 0 := by
  refine AbsoluteGrothendieck.ResiduesAndForms.C.Res.res_eq_zero_of_not_dvd_thm (monic_X_sub_C a) (irreducible_X_sub_C a) _ ?_
  rw [RatFunc.denom_algebraMap]
  exact fun h => not_isUnit_X_sub_C a (isUnit_of_dvd_one h)

open scoped Classical in
theorem res_X_sub_C_simple_pole (a b c : k₀) :
    AbsoluteGrothendieck.ResiduesAndForms.C.Res.res (X - C a) (RatFunc.C c / algebraMap k₀[X] (RatFunc k₀) (X - C b)) =
      if b = a then c else 0 := by
  rw [← RatFunc.algebraMap_C]
  split_ifs with hab
  · subst hab
    have e := AbsoluteGrothendieck.ResiduesAndForms.C.Res.res_X_sub_C_div_pow_thm b (C c) (m := 1) le_rfl
    rw [pow_one] at e
    rw [e]
    simp
  · refine AbsoluteGrothendieck.ResiduesAndForms.C.Res.res_eq_zero_of_not_dvd_thm (monic_X_sub_C a) (irreducible_X_sub_C a) _ ?_
    intro hd
    have h2 := hd.trans (RatFunc.denom_div_dvd (C c) (X - C b))
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_X, eval_C, sub_eq_zero] at h2
    exact hab h2.symm

end Res

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

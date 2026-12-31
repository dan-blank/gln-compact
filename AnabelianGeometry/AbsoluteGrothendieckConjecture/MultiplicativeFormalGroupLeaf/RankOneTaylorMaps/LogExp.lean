import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RankOneTaylorMaps.ExponentialIdentity
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.HasseDerivatives.TaylorMapComparison
import ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps PowerSeries

noncomputable section

variable {Cp : Type} [Field Cp] [CharZero Cp]

theorem log_subst_rescale_exp_sub_one (c : Cp) :
    (log Cp).subst (rescale c (exp Cp) - 1) = C c * X := by
  have hu0 : constantCoeff (rescale c (exp Cp) - 1) = 0 := by
    rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_exp]
    simp
  have hu : HasSubst (rescale c (exp Cp) - 1) := HasSubst.of_constantCoeff_zero' hu0
  have hd : rescale c (exp Cp) * (derivative (R := Cp) (by first | exact ((log Cp)) | apply ((log Cp)) | (unfold MvPolynomial.coeff at *; exact ((log Cp))))).subst (rescale c (exp Cp) - 1) = 1 := by
    have h := congrArg (substAlgHom hu) (one_add_X_mul_dlog (Cp := Cp))
    rw [map_mul, map_add, map_one, coe_substAlgHom, subst_X hu,
      add_sub_cancel] at h
    exact h
  apply derivative.ext
  · rw [derivative_subst hu, map_sub, Derivation.map_one_eq_zero, sub_zero, deriv_rescale_exp,
      Derivation.leibniz, derivative_C, derivative_X, smul_zero, add_zero, smul_eq_mul, mul_one]
    linear_combination (C c) * hd
  · have h0 := constantCoeff_subst_eq_zero hu0 _ (constantCoeff_log (A := Cp))
    refine (show constantCoeff ((log Cp).subst (rescale c (exp Cp) - 1)) = 0 from h0).trans ?_
    simp

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps

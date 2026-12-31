import AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.Basic

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem t1c_θ_indep {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    {d : ℕ} {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH] (Ω : Type) [Field Ω] [Algebra HH Ω]
    (P : MvPolynomial (Fin (d + 1)) K)
    (hP : eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH))
      (fun j => algebraMap HH Ω (extensionVar K d HH j)) P = 0) : P = 0 := by
  have key : ∀ Q : MvPolynomial (Fin (d + 1)) K,
      eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH))
        (fun j => algebraMap HH Ω (extensionVar K d HH j)) Q =
      algebraMap HH Ω (algebraMap (GaussCompletion K d) HH
        (toGaussCompletion K d (algebraMap (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d) Q))) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a =>
      rw [eval₂_C]
      simp only [extensionConstHom, gaussCompletionConst, RingHom.comp_apply,
        IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d),
        MvPolynomial.algebraMap_eq]
    | add p q hp hq =>
      rw [eval₂_add, hp, hq, (algebraMap _ (MvRationalFunctionField K d)).map_add, (toGaussCompletion K d).map_add,
        (algebraMap (GaussCompletion K d) HH).map_add, (algebraMap HH Ω).map_add]
    | mul_X p n hp =>
      rw [eval₂_mul, eval₂_X, hp, map_mul, map_mul, map_mul, map_mul]
      rfl
  rw [key] at hP
  simpa only [map_eq_zero, IsFractionRing.to_map_eq_zero_iff] using hP

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.ConstantFieldExtension

namespace AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
variable {k' : Type} [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] {F' : Type} [Field F']
  [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F'] [Algebra k' F']
  [IsScalarTower k' (RatFunc k') F'] {ι : F →+* F'}

theorem intermediateField_eq_top_of_isConstExt (hι : IsConstExt k k' ι) (M : IntermediateField k' F') (hM : ∀ f : F, ι f ∈ M) : M = ⊤ := by
  have hx : algebraMap (RatFunc k') F' RatFunc.X ∈ M := by
    have := hM (algebraMap (RatFunc k) F RatFunc.X)
    rwa [hι.base, constExtResidue_constExt_X] at this
  have hp : ∀ p : Polynomial k', algebraMap (RatFunc k') F' (algebraMap (Polynomial k') (RatFunc k') p) ∈ M := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p r hp hr => rw [map_add, map_add]; exact add_mem hp hr
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X,
        RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
      exact mul_mem (M.algebraMap_mem c) (pow_mem hx n)
  have hc : ∀ c : RatFunc k', algebraMap (RatFunc k') F' c ∈ M := by
    intro c
    rw [← RatFunc.num_div_denom c, map_div₀]
    exact div_mem (hp _) (hp _)
  obtain ⟨n, b, b', hb⟩ := disj_basis hι
  refine top_le_iff.1 fun z _ => ?_
  rw [← b'.sum_repr z]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, hb]
  exact mul_mem (hc _) (hM _)

end
end AbsoluteGrothendieck.CurvePicardCorrespondences

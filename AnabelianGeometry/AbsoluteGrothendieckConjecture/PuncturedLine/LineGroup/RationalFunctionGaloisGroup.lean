import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.LineGroup.GaloisClosureAutomorphisms

namespace AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev padicRationalFunctionField : Type := IntermediateField.adjoin ℚ_[p] ({RatFunc.X} : Set (RatFunc (Qb p)))

theorem algebraMap_padic_ratFunc_eq_C (c : ℚ_[p]) : algebraMap ℚ_[p] (RatFunc (Qb p)) c = RatFunc.C (algebraMap ℚ_[p] (Qb p) c) := rfl

def ratFuncConstantsAlgHom : Qb p →ₐ[ℚ_[p]] RatFunc (Qb p) := ⟨RatFunc.C, fun c => (algebraMap_padic_ratFunc_eq_C p c).symm⟩

theorem isAlgebraic_padicRationalFunctionField_ratFunc : Algebra.IsAlgebraic (padicRationalFunctionField p) (RatFunc (Qb p)) := by
  let S := algebraicClosure (padicRationalFunctionField p) (RatFunc (Qb p))
  have hC : ∀ c : Qb p, RatFunc.C c ∈ S := fun c => mem_algebraicClosure_iff'.2
    ((Algebra.IsIntegral.isIntegral (R := ℚ_[p]) c).map (ratFuncConstantsAlgHom p)).tower_top
  have hX : RatFunc.X ∈ S := S.algebraMap_mem ⟨RatFunc.X, IntermediateField.subset_adjoin _ _ rfl⟩
  have hP : ∀ f : Polynomial (Qb p), algebraMap _ (RatFunc (Qb p)) f ∈ S := fun f => by
    induction f using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      exact mul_mem (hC a) (pow_mem hX n)
  refine ⟨fun f => mem_algebraicClosure_iff.1 (show f ∈ S from ?_)⟩
  rw [← RatFunc.num_div_denom f]
  exact div_mem (hP _) (hP _)

instance lx_alg : Algebra.IsAlgebraic (padicRationalFunctionField p) (RatFuncAlgClosure p) :=
  haveI := isAlgebraic_padicRationalFunctionField_ratFunc p
  Algebra.IsAlgebraic.trans (padicRationalFunctionField p) (RatFunc (Qb p)) (RatFuncAlgClosure p)

instance lx_gal : IsGalois (padicRationalFunctionField p) (RatFuncAlgClosure p) := by
  have : IsAlgClosure (padicRationalFunctionField p) (RatFuncAlgClosure p) := ⟨inferInstance, inferInstance⟩
  have : CharZero (padicRationalFunctionField p) := algebraRat.charZero _
  exact IsGalois.mk

variable {p}

end
end AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup

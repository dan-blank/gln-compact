import ForMathlib.Field.Adjoin
import ForMathlib.Field.LinearDisjointness.RegularExtension
later_mathlib

open IntermediateField MvPolynomial Set

universe u

section Field

variable {k L σ τ ι : Type*} [Field k] [Field L] [Algebra k L]

theorem IntermediateField.isTranscendenceBasis_of_isAlgebraic {E : IntermediateField k L}
    {x : σ → E} (independent : AlgebraicIndependent k fun i ↦ (x i : L))
    (algebraic : ∀ a ∈ E, IsAlgebraic (adjoin k (range fun i ↦ (x i : L))) a) :
    IsTranscendenceBasis k x := by
  refine (AlgebraicIndependent.of_comp E.val independent).isTranscendenceBasis_iff_isAlgebraic.2
    ⟨fun a ↦ isAlgebraic_adjoin_iff.1 ?_⟩
  have in_L : IsAlgebraic ((adjoin k (range x)).map E.val) (a : L) := by
    rw [adjoin_map, ← range_comp]
    exact algebraic a a.2
  exact (isAlgebraic_ringHom_iff_of_comp_eq (equivMap _ E.val) E.val E.val.injective rfl).1 in_L

theorem IntermediateField.isTranscendenceBasis_of_forall_isAlgebraic {s : Set L}
    {x : σ → adjoin k s} (independent : AlgebraicIndependent k fun i ↦ (x i : L))
    (algebraic : ∀ a ∈ s, IsAlgebraic (adjoin k (range fun i ↦ (x i : L))) a) :
    IsTranscendenceBasis k x :=
  isTranscendenceBasis_of_isAlgebraic independent fun a ha ↦
    (isAlgebraic_algebraMap (⟨a, ha⟩ : adjoin k s)).of_intermediateField_adjoin algebraic

theorem Algebra.EssFiniteType.trans {W : Type*} [Field W] [Algebra k W] [Algebra W L]
    [IsScalarTower k W L] (base : EssFiniteType k W) (fibre : EssFiniteType W L) :
    EssFiniteType k L :=
  .comp k W L

theorem IsTranscendenceBasis.finiteDimensional_adjoin [Algebra.EssFiniteType k L] {z : σ → L}
    (hz : IsTranscendenceBasis k z) : FiniteDimensional (adjoin k (range z)) L :=
  have := hz.isAlgebraic_field
  have := Algebra.EssFiniteType.of_comp k (adjoin k (range z)) L
  Algebra.finite_of_essFiniteType_of_isAlgebraic

end Field

import Mathlib

noncomputable section

open Classical Polynomial

namespace PadicSections.G.GradedPolynomialSubring

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (E1 : IntermediateField F Ω)

def PS {r : ℕ} (ye : Fin (r + 1) → E1) : Subalgebra F E1[X] :=
  Algebra.adjoin F (Set.range fun i => C (ye i) * X)

def CoefficientGradedSubalgebra (U : ℕ → Submodule F Ω) (h1 : (1 : Submodule F Ω) ≤ U 0)
    (hmul : ∀ a b, U a * U b ≤ U (a + b)) : Subalgebra F E1[X] where
  carrier := {Q | ∀ m, ((Q.coeff m : E1) : Ω) ∈ U m}
  mul_mem' := by
    intro a b ha hb m
    simp only [Set.mem_ofPred_eq] at *
    rw [coeff_mul]
    push_cast
    refine Submodule.sum_mem _ (fun x hx => ?_)
    have hx' := (Finset.HasAntidiagonal.mem_antidiagonal).1 hx
    have := hmul x.1 x.2 (Submodule.mul_mem_mul (ha x.1) (hb x.2))
    rw [hx'] at this
    exact this
  add_mem' := by
    intro a b ha hb m
    simp only [Set.mem_ofPred_eq, coeff_add] at *
    push_cast
    exact Submodule.add_mem _ (ha m) (hb m)
  algebraMap_mem' := by
    intro c
    show ∀ m, ((((algebraMap F E1[X]) c).coeff m : E1) : Ω) ∈ U m
    intro m
    rw [Polynomial.algebraMap_apply, coeff_C]
    split_ifs with hm
    · subst hm
      apply h1
      exact Submodule.mem_one.2 ⟨c, rfl⟩
    · simp

end PadicSections.G.GradedPolynomialSubring

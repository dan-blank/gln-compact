import AbcConjecture.NumberFields.Foundations.Statement

noncomputable section
namespace AbcNumberFields.PlaneModel
open NumberField MvPolynomial IntermediateField Module
open scoped WithZero

abbrev Qb := AlgebraicClosure ℚ

section
variable (Ω : Type) [Field Ω] [Algebra Qb Ω]

def Place := {v : Valuation Ω ℤᵐ⁰ // Function.Surjective v ∧ ∀ a : Qb, a ≠ 0 → v (algebraMap Qb Ω a) = 1}

end

end AbcNumberFields.PlaneModel

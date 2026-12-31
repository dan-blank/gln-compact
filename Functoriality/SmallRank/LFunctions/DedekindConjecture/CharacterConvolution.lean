import Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
open MeasureTheory Filter Topology
open scoped ComplexConjugate NNReal
open SimpleTraceFormula (cv adj)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.convolutionStatement_holds
structure Ac {H : Type} [Group H] (U : Subgroup H) (B A : H → ℂ) : Prop where
  h0 : ∀ x ∉ U, B x = 0
  h1 : ∀ u ∈ U, B u * B u⁻¹ = 1
  hl : ∀ u ∈ U, ∀ g, A (u * g) = B u * A g
  hr : ∀ u ∈ U, ∀ g, A (g * u) = B u * A g
section one
variable {H : Type} [Group H] [MeasurableSpace H] (μ : Measure H) {A B : H → ℂ} {U : Subgroup H}
theorem conv_left_of_isBiEquivariant (hm : MeasurableSet (U : Set H)) (h : Ac U B A) (g : H) : cv μ B A g = μ.real U * A g := by
  have e : (fun y => B y * A (y⁻¹ * g)) = (U : Set H).indicator fun _ => A g := by
    funext y
    by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem (by exact hy), h.hl _ (inv_mem hy), ← mul_assoc, h.h1 _ hy, one_mul]
    · rw [Set.indicator_of_notMem (by exact hy), h.h0 _ hy, zero_mul]
  show ∫ y, B y * A (y⁻¹ * g) ∂μ = _
  rw [e, integral_indicator_const _ hm, Complex.real_smul]
end one
end DedekindConjecture.convolutionStatement_holds

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.ClosedSpanOperatorsKey
section gen
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (S : Set E)

abbrev ClosedSpan₂ : Submodule ℂ E := (Submodule.span ℂ S).topologicalClosure

instance closedSpan_completeSpace : CompleteSpace (ClosedSpan₂ S) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem eqOn_closedSpan {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (A B : E →L[ℂ] F) (h : ∀ s ∈ S, A s = B s) :
    ∀ w ∈ ClosedSpan₂ S, A w = B w := by
  intro w hw
  have h1 : Set.EqOn A B (Submodule.span ℂ S) :=
    LinearMap.eqOn_span' (f := (A : E →ₗ[ℂ] F)) (g := (B : E →ₗ[ℂ] F)) h
  have h2 := h1.closure A.continuous B.continuous
  have hw' : w ∈ closure (Submodule.span ℂ S : Set E) := by
    rw [← Submodule.topologicalClosure_coe]; exact hw
  exact h2 hw'

theorem orth_of (w : E) (h : ∀ s ∈ S, inner ℂ s w = 0) : w ∈ (ClosedSpan₂ S)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro s hs
  have := eqOn_closedSpan S (innerSL ℂ w) 0 (fun s hs' => by
    rw [innerSL_apply_apply, zero_apply, inner_eq_zero_symm]; exact h s hs') s hs
  rw [innerSL_apply_apply, zero_apply, inner_eq_zero_symm] at this
  exact this

theorem mapsTo_closedSpan (A : E →L[ℂ] E) (h : ∀ s ∈ S, A s ∈ ClosedSpan₂ S) : ∀ w ∈ ClosedSpan₂ S, A w ∈ ClosedSpan₂ S := by
  have hle : Submodule.span ℂ S ≤ (ClosedSpan₂ S).comap (A : E →ₗ[ℂ] E) := Submodule.span_le.mpr h
  have hcl : (Submodule.span ℂ S).topologicalClosure ≤ (ClosedSpan₂ S).comap (A : E →ₗ[ℂ] E) :=
    Submodule.topologicalClosure_minimal _ hle
      ((Submodule.isClosed_topologicalClosure (Submodule.span ℂ S)).preimage A.continuous)
  exact fun w hw => hcl hw

theorem subset_K : S ⊆ ClosedSpan₂ S := fun s hs =>
  Submodule.le_topologicalClosure _ (Submodule.subset_span hs)

end gen

end ArtinGaloisProofs.ClosedSpanOperatorsKey

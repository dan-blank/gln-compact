import AbelianVarieties.IsogenyEstimate.IsogenyEstimateStatement
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Part01
import AbelianVarieties.IsogenyEstimate.Velu.HeightBounds
import AbelianVarieties.IsogenyEstimate.LegendreCurve.ValuationBound
import AbelianVarieties.IsogenyEstimate.LegendreCurve.ComplexBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.CubicRootHeights

open Polynomial WeierstrassCurve.Affine

noncomputable section

lemma exists_nf (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (S : Set ℂ)
    (hS : S.Finite) (hSi : ∀ x ∈ S, IsIntegral ℚ x) :
    ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧ (∀ a, ι a ∈ F) ∧ S ⊆ F := by
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin hSi
  have : FiniteDimensional ℚ ι.toRatAlgHom.fieldRange :=
    (AlgEquiv.ofInjectiveField ι.toRatAlgHom).toLinearEquiv.finiteDimensional
  refine ⟨ι.toRatAlgHom.fieldRange ⊔ IntermediateField.adjoin ℚ S, inferInstance, ?_, ?_⟩
  · intro a
    exact (le_sup_left : ι.toRatAlgHom.fieldRange ≤ _) ⟨a, rfl⟩
  · intro x hx
    exact (le_sup_right : IntermediateField.adjoin ℚ S ≤ _) (IntermediateField.subset_adjoin ℚ S hx)

end

end IsogenyEstimate.TranscendenceArgument.CubicRootHeights

namespace IsogenyEstimate.TranscendenceArgument.CubicRootHeights

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.V.VeluHeightBounds

noncomputable section

section Entries

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

def S1 {α : Type*} (s : Set α) (x : α → F) (l : F) : F :=
  ∑ᶠ i ∈ s, (3 * x i ^ 2 + 2 * a2 l * x i + l)

def S2 {α : Type*} (s : Set α) (x : α → F) (l : F) : F :=
  ∑ᶠ i ∈ s, (2 * (x i * (x i - 1) * (x i - l)) + x i * (3 * x i ^ 2 + 2 * a2 l * x i + l))

structure Rel (l t1 t2 : F) (r : Fin 3 → F) : Prop where
  c2 : -(r 0 + r 1 + r 2) = -(1 + l)
  c1 : r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = l - 5 * t1
  c0 : -(r 0 * r 1 * r 2) = -4 * a2 l * t1 - 7 * t2

end Entries

end

end IsogenyEstimate.TranscendenceArgument.CubicRootHeights

import Mathlib
import AnabelianGeometry.Foundations.Curves.DiagonalCentre.TrivialPoint

noncomputable section

open Classical

namespace PadicSections.G.Mv.DiagonalFunctionData

open PadicSections.G.ThetaVarieties

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {C : Cv K Ω}

def Dat (L0 : IntermediateField K Ω) (S : Sf T C C) {n : ℕ} (E : Fin n → C.CurvePlace₂) (v : C.F)
    (α : Fin n → C.F) : Prop :=
  Function.Injective E ∧ (∀ i, C.IsRationalPointOver L0 (E i) ∧ E i ≠ C.inf) ∧ n = C.g ∧
    C.ℓ (∑ i, C.pnt (E i)) = 1 ∧
    v ∈ C.FunctionSubfieldOver L0 ∧ v ∈ B.LSp (C.nInf (3 * (C.g : ℤ)) - ∑ i, C.pnt (E i)) ∧
    (∀ i, B.IsUnif (E i) v) ∧
    (∀ i, α i ∈ S.Δ₁.FormsWithBoundedPoles 0 ∧ α i ∈ C.FunctionSubfieldOver L0) ∧
    (∀ i j, C.vl (E j) (α i / S.Δ₁.dr v) = if i = j then 1 else 0)

def IsDualFunctionFamily (L0 : IntermediateField K Ω) {n : ℕ} (E : Fin n → C.CurvePlace₂) (w : Fin n → C.F) : Prop :=
  ∀ j, w j ∈ B.LSp (C.nInf (3 * (C.g : ℤ))) ∧ w j ∈ C.FunctionSubfieldOver L0 ∧ ∀ i, C.vl (E i) (w j) = if i = j then 1 else 0

end

end PadicSections.G.Mv.DiagonalFunctionData

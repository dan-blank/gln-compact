import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.CurveAutomorphisms
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Correspondences
import AnabelianGeometry.Foundations.Curves.RationalModel.Main
import AnabelianGeometry.Foundations.Curves.LeadingCoefficient.Main
import AnabelianGeometry.Foundations.Curves.PlaceSpecialization.ValueCriterion
import AnabelianGeometry.Foundations.Curves.GenericTuples.Specialization

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section A

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable (k) in
def CoordinateFunctionData (C : Cv K Ω) (P : C.CurvePlace₂) {T : ThetaVarietyData K Ω} {N : ℕ} (ψ : Fin N → T.M → Ω) (y : T.M)
    (f : Fin N → Fin N → C.F) : Prop :=
  ∀ j j0, ψ j0 y ≠ 0 → f j j0 ∈ C.FunctionSubfieldOver (k0 K k Ω) ∧ C.vl P (f j j0) = ψ j y / ψ j0 y

variable (hGv : GenericValuesStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (h0 : C.IsCurveModel) {P : C.CurvePlace₂}
  (hP : C.IsGenericPointOver (k0 K k Ω) P) {T : ThetaVarietyData K Ω} {N : ℕ} {ψ : Fin N → T.M → Ω} {y : T.M}
  {f : Fin N → Fin N → C.F} (hf : CoordinateFunctionData k C P ψ y f)

include hGv hp hU h0 hP hf

end A

end PadicSections.G.Mv

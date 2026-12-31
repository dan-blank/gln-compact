import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem isAlgClosed_constants₃ {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) :
    IsAlgClosed (k0 K k Ω) := by
  have : IsAlgClosure K k := hU.2.1
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  exact IsAlgClosed.of_ringEquiv k _ (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K k Ω)).toRingEquiv

end PadicSections.G

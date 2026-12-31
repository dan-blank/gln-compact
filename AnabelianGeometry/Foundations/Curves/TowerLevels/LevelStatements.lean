import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def UniversalDomainExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k] [Algebra K k]
    [IsAlgClosure K k], ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (_ : Algebra k Ω) (_ : IsScalarTower K k Ω),
      IsUniversalDomain p K k Ω ∧ IsUniversalDomain p k k Ω

end PadicSections.G.Mv

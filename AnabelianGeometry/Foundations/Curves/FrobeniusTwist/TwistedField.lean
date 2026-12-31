import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.TowerPairs

noncomputable section

open Classical

namespace PadicSections.G.TwistedFieldSpan

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

def TwF (C : Cv k Ω) (_τ : Ω ≃+* Ω) : Type := C.F

instance instFieldTwF (C : Cv k Ω) (τ : Ω ≃+* Ω) : Field (TwF C τ) := inferInstanceAs (Field C.F)

instance instAlgTwF (C : Cv k Ω) (τ : Ω ≃+* Ω) : Algebra Ω (TwF C τ) :=
  @RingHom.toAlgebra Ω (TwF C τ) _ _ ((algebraMap Ω C.F).comp τ.toRingHom)

instance instAlgKTwF (C : Cv k Ω) (τ : Ω ≃+* Ω) : Algebra k (TwF C τ) :=
  ((algebraMap Ω (TwF C τ)).comp (algebraMap k Ω)).toAlgebra

instance instTowTwF (C : Cv k Ω) (τ : Ω ≃+* Ω) : IsScalarTower k Ω (TwF C τ) :=
  IsScalarTower.of_algebraMap_eq' rfl

end PadicSections.G.TwistedFieldSpan

import Mathlib
import AnabelianGeometry.Foundations.Curves.Chebotarev.ClassCountStatements
import AnabelianGeometry.Foundations.Curves.ChebotarevClassCount.AbstractCount
import AnabelianGeometry.Foundations.Curves.ChebotarevClassCount.FiniteInvariantClasses
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero

namespace PadicSections
namespace G
namespace FunctionFieldChebotarev

open AbsoluteGrothendieck.ClassGroupPTorsion PadicSections.B PadicSections.O

theorem placePermOfAut_pow {k F : Type} [Field k] [Field F] [Algebra k F] (s0 : ConstantPreservingAut₃ k F) (r : ℕ) :
    K.PlacePermOfAut s0 ^ r = K.PlacePermOfAut (ConstantPreservingAutPowers.pow s0 r) := by
  ext V
  rw [K.placePermOfAut_pow_eq_push_pow]
  rfl

theorem finite_orbit_pow {k F : Type} [Field k] [Field F] [Algebra k F] (s0 : ConstantPreservingAut₃ k F)
    (ho : ∀ x : F, {y : F | ∃ m : ℕ, (⇑s0.σ)^[m] x = y}.Finite) (r : ℕ) :
    ∀ x : F, {y : F | ∃ m : ℕ, (⇑(ConstantPreservingAutPowers.pow s0 r).σ)^[m] x = y}.Finite := by
  intro x
  refine (ho x).subset ?_
  rintro y ⟨m, rfl⟩
  refine ⟨r * m, ?_⟩
  have e : (⇑(ConstantPreservingAutPowers.pow s0 r).σ) = (⇑s0.σ)^[r] := funext fun z => constantPreservingAut_pow_apply₂ s0 r z
  rw [e, ← Function.iterate_mul]

end FunctionFieldChebotarev
end G
end PadicSections

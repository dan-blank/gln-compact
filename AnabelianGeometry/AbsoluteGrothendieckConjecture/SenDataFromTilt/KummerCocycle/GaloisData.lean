import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.Cocycle
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.Action

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

namespace AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem inertiaCyclotomicCharVal_mul (σ τ : padicInertiaSubgroup p) : inertiaCyclotomicCharVal p (σ * τ) = inertiaCyclotomicCharVal p σ * inertiaCyclotomicCharVal p τ := by
  simp [inertiaCyclotomicCharVal, map_mul]

variable {c : padicInertiaSubgroup p → ℤ_[p]}

theorem padicInertiaSubgroup_smul_zero (σ : padicInertiaSubgroup p) : σ • (0 : ℂ_[p]) = 0 :=
  map_zero (galoisExtendCompletion (σ : padicAbsGaloisGroup p))

theorem padicInertiaSubgroup_smul_one (σ : padicInertiaSubgroup p) : σ • (1 : ℂ_[p]) = 1 :=
  map_one (galoisExtendCompletion (σ : padicAbsGaloisGroup p))

end AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData

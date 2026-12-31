import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.AutomorphismDegree

noncomputable section

namespace PadicSections
namespace G
namespace LinearFactorNotPower

open ConstantAutomorphismDegree

variable {p : ℕ} [Fact p.Prime]

theorem transcendental_zmod_zz : Transcendental (ZMod p) (HE.ratFuncVariableInClosure (F := ZMod p)) := by
  have h1 : Transcendental (ZMod p) (RatFunc.X : RatFunc (ZMod p)) := by
    rw [← RatFunc.algebraMap_X]
    exact (transcendental_algebraMap_iff (RatFunc.algebraMap_injective (ZMod p))).mpr
      (Polynomial.transcendental_X (ZMod p))
  exact (transcendental_algebraMap_iff
    (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))).injective).mpr h1

section

variable (F₀ : IntermediateField (ZMod p) (HE.Cl (RatFunc (ZMod p)))) [Algebra.IsAlgebraic (ZMod p) F₀]

theorem transcendental_zz : Transcendental F₀ (HE.ratFuncVariableInClosure (F := ZMod p)) :=
  (Algebra.IsAlgebraic.transcendental_iff (ZMod p) F₀).mp transcendental_zmod_zz

theorem iota_hyp : nonZeroDivisors (Polynomial F₀) ≤ (nonZeroDivisors (HE.Cl (RatFunc (ZMod p)))).comap
    (Polynomial.eval₂RingHom (algebraMap F₀ (HE.Cl (RatFunc (ZMod p)))) (HE.ratFuncVariableInClosure (F := ZMod p))) := by
  intro P hP
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
  have hP0 : P ≠ 0 := nonZeroDivisors.ne_zero hP
  intro h
  exact transcendental_zz F₀ ⟨P, hP0, h⟩

def iota : RatFunc F₀ →+* HE.Cl (RatFunc (ZMod p)) :=
  RatFunc.liftRingHom (Polynomial.eval₂RingHom (algebraMap F₀ _) (HE.ratFuncVariableInClosure (F := ZMod p))) (iota_hyp F₀)

end

end LinearFactorNotPower
end G
end PadicSections

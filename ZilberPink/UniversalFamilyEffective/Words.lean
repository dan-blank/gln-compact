import ZilberPink.SiegelEffective.ScaleArithmetic
import ZilberPink.SiegelEffective.OptimalSubvarieties.Defs
import ZilberPink.UniversalFamily.Hypotheses.Part03
import ZilberPink.UniversalFamily.ArithmeticHypotheses.Part01

set_option autoImplicit false
noncomputable section
namespace UniversalFamilyEffective
open SiegelZilberPink HypothesesPart1 Matrix Complex MvPolynomial
open SiegelEffective (Big E powerTower)
open HypothesesPart1.AR (Fld ht lrd Wt Mov rt Pts Nm NoArc Tor NBm IDm Sy tz)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def DegF {A κ : Type} (θ : A → κ → ℂ) (w ω : ℕ) (W : Set A) : Prop := ∀ c : Fin (w + 2) → κ,
  ∃ P : MvPolynomial (Fin (w + 2)) ℂ, P ≠ 0 ∧ SiegelEffective.Form Set.univ ω P ∧ ∀ p ∈ W, eval (θ p ∘ c) P = 0

end UniversalFamilyEffective

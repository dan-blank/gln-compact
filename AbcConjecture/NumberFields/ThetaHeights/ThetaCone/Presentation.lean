module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Degree

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g : ℕ}

abbrev thetaField (M : ℕ) (a : Characteristic g M) : BaseField g :=
  algebraMap (BaseRing g) (BaseField g) (thetaNull M a)

structure ThetaPresentation (g M : ℕ) where
  η : Type
  [fη : Fintype η]
  [dη : DecidableEq η]
  wt : η → ℕ
  gen : η → BaseField g
  root : η
  gen_root : gen root = algebraMap ℂ (BaseField g) (levelRoot M)
  wt_root : wt root = 0
  isFraction : ∀ y, IsFractionOfDegree (wt y) (gen y)
  mem_field : ∀ y, gen y ∈ modularField g M
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial (Characteristic g M) ℤ), q.Monic ∧
    q.eval₂ (eval₂Hom (Int.castRingHom (BaseField g)) (thetaField M)) (gen y) = 0
  le_adjoin : modularSub g M ≤ Algebra.adjoin ℚ (Set.range (Sum.elim (thetaField M) gen))
  normal : IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range (Sum.elim (thetaField M) gen)))

attribute [instance] ThetaPresentation.fη ThetaPresentation.dη

namespace ThetaPresentation

variable {M : ℕ} (P : ThetaPresentation g M)

abbrev Index : Type := Characteristic g M ⊕ P.η

def allGen : P.Index → BaseField g := Sum.elim (thetaField M) P.gen

def weight : P.Index → ℕ := Sum.elim (fun _ => 1) P.wt

def ideal : Ideal (MvPolynomial P.Index ℤ) :=
  RingHom.ker (aeval P.allGen : MvPolynomial P.Index ℤ →ₐ[ℤ] BaseField g)

def ring : Subalgebra ℚ (BaseField g) := Algebra.adjoin ℚ (Set.range P.allGen)

end ThetaPresentation



end AbcNumberFields.ThetaHeights

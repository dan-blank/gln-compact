import ArtinConjecture.GaloisFields.TraceFormula.NonsplitLeftTranslation.OrbitPointShift
import ArtinConjecture.GaloisFields.LFunctions.RankinSelbergSmoothing.TestFunctionAverage
import ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.JointIntegrability
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LeftColumnCoordinates
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QL G)

def Low (n r j : ℕ) (X : Fin (j - r) × Fin r → Q.y.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i c =>
  if h : r ≤ i.val ∧ i.val < j ∧ c.val < r then Q.δv * Q.e.f (X (⟨i.val - r, by omega⟩, ⟨c.val, h.2.2⟩)) else 0

section
variable {n r j L : ℕ}

theorem uJ_sub_one_sub_low_apply_eq_zero (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K) :
    ∀ i m : Fin n, (m.val < r ∨ i.val < r) →
      (Q.uJ n r j X yd yk (fun _ => 0) - 1 - Low Q n r j X) i m = 0 := by
  intro i m h
  simp only [QL.uJ, Low, of_apply, Matrix.sub_apply, Matrix.one_apply]
  split_ifs <;> first | (exfalso; omega) | simp

end


section
variable {n r j L : ℕ}

theorem E_Low (X : Fin (j - r) × Fin r → Q.y.K) (Y : Fin (n - r) → Fin r → Q.y.K) :
    LowerBlock Q n r Y * Low Q n r j X = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [LowerBlock, Low, of_apply]
  split_ifs <;> first | (exfalso; omega) | simp

end


end ArtinGaloisProofs.LeftColumnCoordinates

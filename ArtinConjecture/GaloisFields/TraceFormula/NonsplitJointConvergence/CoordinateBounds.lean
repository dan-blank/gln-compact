import ArtinConjecture.GaloisFields.TraceFormula.NonsplitJointConvergence.Continuity
import ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitalConvergence.CoordinateBounds
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertOrbitalJointIntegrability
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

open ArtinGaloisProofs.InertUnramifiedVector (det_deltaUnitriangular)
open ArtinGaloisProofs.WhittakerOfAverage (continuous_unipotentSection₃)
open ArtinGaloisProofs.a5y_conv (eN submatrix_ul_eq_fromBlocks)
variable {n r j : ℕ}

theorem sub_inj (h : r ≤ n) (M N : Matrix (Fin n) (Fin n) Q.x.K)
    (hMN : M.submatrix (eN h) (eN h) = N.submatrix (eN h) (eN h)) : M = N := by
  refine Matrix.ext fun i c => ?_
  have := congrFun (congrFun hMN ((eN h).symm i)) ((eN h).symm c)
  simpa using this

theorem upperLeft_map_mul (h : r ≤ n) (a b : Matrix (Fin r) (Fin r) Q.x.K) : Q.ul n (a * b) = Q.ul n a * Q.ul n b := by
  apply sub_inj Q h
  rw [← Matrix.submatrix_mul_equiv _ _ _ (eN h) _, submatrix_ul_eq_fromBlocks, submatrix_ul_eq_fromBlocks, submatrix_ul_eq_fromBlocks, Matrix.fromBlocks_multiply]
  simp

theorem core (hr1 : 1 ≤ r) (hr : r ≤ n) (h2r : 2 * r ≤ n) (hrj : r ≤ j) (hjn : j < n)
    (PB : ∀ M : ℝ, ∃ B : ℝ, ∀ (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
        (z : Fin r × Fin (n - j - 1) → Q.x.K),
        (∀ a b, ‖Q.act (Q.sX n r (Q.eJ n r j)) (Q.stabiliserQuotientSection n r j X yd yk z) a b‖ ≤ M) →
        (∀ i, ‖X i‖ ≤ B) ∧ (∀ i, ‖yd i‖ ≤ B) ∧ (∀ i, ‖yk i‖ ≤ B) ∧ (∀ i, ‖z i‖ ≤ B))
    (hdet : ∀ X yd yk z, IsUnit (Q.stabiliserQuotientSection n r j X yd yk z).det)
    (g : Matrix (Fin r) (Fin r) Q.x.K) (hg : IsUnit g.det) (M : ℝ) :
    ∃ B : ℝ, ∀ (U : Tri (j + r - n + 1) → Q.y.K) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K)
      (yk : TYk n r j → Q.x.K) (z : Fin r × Fin (n - j - 1) → Q.x.K),
      (∀ a b, ‖Q.act (Q.sX n r (Q.eJ n r j))
        (Q.stabiliserQuotientSection n r j X yd yk z * Q.ul n (Q.upperLeftEmbed (j + r - n + 1) r (Q.unipotentQuotientRepresentative U) * g)) a b‖ ≤ M) →
      (∀ i, ‖U i‖ ≤ B) ∧ (∀ i, ‖X i‖ ≤ B) ∧ (∀ i, ‖yd i‖ ≤ B) ∧ (∀ i, ‖yk i‖ ≤ B) ∧ (∀ i, ‖z i‖ ≤ B) := by
  intros; apply _root_.ArtinGaloisProofs.InertOrbitalIntegrability.jj.core <;> assumption

end ArtinGaloisProofs.InertOrbitalJointIntegrability

import ArtinConjecture.GaloisFields.TraceFormula.NonsplitJointConvergence.BlockEquations
import ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitalConvergence.ProperOrbitMap
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertOrbitalJointIntegrability.oj
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.a5y_conv (eN val_eN_inl val_eN_inr submatrix_sX_eq_fromBlocks₂ bar_mul bar_up)
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r j : ℕ}

variable (h : r ≤ n) (hrj : r ≤ j) (h2 : 2 * r < n) (hjn : j < n)

include h hrj h2 hjn in

include h hrj h2 hjn in
theorem p_bound (M : ℝ) : ∃ B : ℝ, ∀ (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K)
    (yk : TYk n r j → Q.x.K) (z : Fin r × Fin (n - j - 1) → Q.x.K),
    (∀ a b, ‖Q.act (Q.sX n r (Q.eJ n r j)) (Q.stabiliserQuotientSection n r j X yd yk z) a b‖ ≤ M) →
      (∀ i, ‖X i‖ ≤ B) ∧ (∀ i, ‖yd i‖ ≤ B) ∧ (∀ i, ‖yk i‖ ≤ B) ∧ (∀ i, ‖z i‖ ≤ B) := by
  intros; apply _root_.ArtinGaloisProofs.InertOrbitalIntegrability.p_bound <;> assumption

end ArtinGaloisProofs.InertOrbitalJointIntegrability.oj

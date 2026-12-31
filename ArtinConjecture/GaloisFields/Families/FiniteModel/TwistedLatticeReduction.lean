import ArtinConjecture.GaloisFields.Statements.CohomologyComparison.UniformLevel
import ArtinConjecture.GaloisFields.Families.ComplexIndependence.MatrixHomotopy
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam TensorProduct
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CochainReductionModIdeal
open ArtinGalois.Fam.UniformLevelHeckeOperators
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} (W0 : BasicWeightData D)
  {R : Type} [CommRing R] [Algebra c.O R] {R' : Type} [CommRing R'] [Algebra c.O R']

theorem latticeReduction_smul (σ : R →ₐ[c.O] R') (a : R) (x : BasicLatticeBaseChange W0 (c := c) R) : jR W0 σ (a • x) = σ a • jR W0 σ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r v =>
    show jR W0 σ ((a * r) ⊗ₜ v) = σ a • ((σ r) ⊗ₜ v)
    show σ (a * r) ⊗ₜ v = _
    rw [map_mul, TensorProduct.smul_tmul']; rfl
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

theorem twAct_change (σ : R →ₐ[c.O] R') {U : Type} (act : U → PadicGeneralLinearProduct D) (ε : U → Rˣ) (ε' : U → R'ˣ)
    (he : ∀ u, (ε' u : R') = σ (ε u)) (u : U) (hu : ∀ x ∈ DescendedBasicLattice c W0, WeylModulePadicRepresentation (WFb W0) (act u) x ∈ DescendedBasicLattice c W0)
    (x : BasicLatticeBaseChange W0 (c := c) R) :
    jR W0 σ (twAct (DescendedBasicLattice c W0) R act ε u x) = twAct (DescendedBasicLattice c W0) R' act ε' u (jR W0 σ x) := by
  simp only [twAct, dif_pos hu, LinearMap.smul_apply]
  rw [latticeReduction_smul, he]
  refine congrArg _ ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r v => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

variable {φ : LevelWeightDiamondAlgebra D c n →+* R} {φ' : LevelWeightDiamondAlgebra D c n →+* R'} {cc : ℕ}

end ArtinGaloisProofs.CochainReductionModIdeal

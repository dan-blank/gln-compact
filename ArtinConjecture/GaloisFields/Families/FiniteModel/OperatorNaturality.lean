import ArtinConjecture.GaloisFields.Families.FiniteModel.TwistedLatticeReduction
import ArtinConjecture.GaloisFields.Families.ComparisonMap.DiagonalConjugation
import ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.DiagonalCommutation
import ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.FiniteCosets
import ArtinConjecture.GaloisFields.Families.HomotopyActions.HeckeConvolution
import ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.RightInvariance
import ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.DoubleCosetOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CochainReductionModIdeal
open ArtinGalois.Fam.UniformLevelHeckeOperators
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} (W0 : BasicWeightData D)
  {R : Type} [CommRing R] [Algebra c.O R] {R' : Type} [CommRing R'] [Algebra c.O R']

theorem twIsAct_map (σ : R →ₐ[c.O] R') {U : Type} [Monoid U] (act : U → PadicGeneralLinearProduct D) (ε : U → Rˣ) (ε' : U → R'ˣ)
    (he : ∀ u, (ε' u : R') = σ (ε u)) (h : TwIsAct (DescendedBasicLattice c W0) R act ε) : TwIsAct (DescendedBasicLattice c W0) R' act ε' := by
  have hext : ∀ L L' : BasicLatticeBaseChange W0 (c := c) R' →ₗ[R'] BasicLatticeBaseChange W0 (c := c) R', (∀ x, L (jR W0 σ x) = L' (jR W0 σ x)) → L = L' :=
    fun L L' hL => LinearMap.ext fun y => by
      induction y using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | tmul r v =>
        have e : (r ⊗ₜ v : BasicLatticeBaseChange W0 (c := c) R') = r • jR W0 σ ((1 : R) ⊗ₜ v) := by
          show _ = r • (σ (1 : R) ⊗ₜ v)
          rw [map_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [e, map_smul, map_smul, hL]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
  refine ⟨h.1, hext _ _ fun x => ?_, fun u v => hext _ _ fun x => ?_⟩
  · rw [← twAct_change W0 σ act ε ε' he 1 (h.1 1), h.2.1]; rfl
  · rw [Module.End.mul_apply, ← twAct_change W0 σ act ε ε' he _ (h.1 _), ← twAct_change W0 σ act ε ε' he _ (h.1 v),
      ← twAct_change W0 σ act ε ε' he _ (h.1 u), h.2.2]
    rfl

theorem twRep_change (σ : R →ₐ[c.O] R') {U : Type} [Monoid U] (act : U → PadicGeneralLinearProduct D) (ε : U → Rˣ) (ε' : U → R'ˣ)
    (he : ∀ u, (ε' u : R') = σ (ε u)) (h : TwIsAct (DescendedBasicLattice c W0) R act ε) (u : U) (x : BasicLatticeBaseChange W0 (c := c) R) :
    jR W0 σ (twRep (DescendedBasicLattice c W0) R act ε u x) = twRep (DescendedBasicLattice c W0) R' act ε' u (jR W0 σ x) := by
  simp only [twRep, dif_pos h.2, dif_pos (twIsAct_map W0 σ act ε ε' he h).2]
  exact twAct_change W0 σ act ε ε' he u (h.1 u) x

variable {φ : LevelWeightDiamondAlgebra D c n →+* R} {φ' : LevelWeightDiamondAlgebra D c n →+* R'} {cc : ℕ}

theorem coefficientAction_ringChange (σ : R →ₐ[c.O] R') (hφ : ∀ s, φ' s = σ (φ s))
    (h : TwIsAct (DescendedBasicLattice c W0) R (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusInRing φ u.1)) (u : LevelSubgroup D n cc)
    (x : BasicLatticeBaseChange W0 (c := c) R) : jR W0 σ (baseChangeTwistedRep W0 φ cc u x) = baseChangeTwistedRep W0 φ' cc u (jR W0 σ x) :=
  twRep_change W0 σ _ _ _ (fun _ => hφ _) h u x

theorem scAct_change (σ : R →ₐ[c.O] R') (r : Ql B.p) (g : PadicGeneralLinearProduct D) (x : BasicLatticeBaseChange W0 (c := c) R) :
    jR W0 σ (scAct D (DescendedBasicLattice c W0) R r g x) = scAct D (DescendedBasicLattice c W0) R' r g (jR W0 σ x) := by
  unfold scAct
  split_ifs with h
  · induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => rfl
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  · simp

theorem normalizedAction_ringChange (σ : R →ₐ[c.O] R') (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) (x : BasicLatticeBaseChange W0 (c := c) R) :
    jR W0 σ (centralElementAction W0 R w π x) = centralElementAction W0 R' w π (jR W0 σ x) := by
  unfold centralElementAction
  split_ifs with h
  · exact scAct_change W0 σ _ _ x
  · simp

end ArtinGaloisProofs.CochainReductionModIdeal

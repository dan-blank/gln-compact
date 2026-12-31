import Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.BasePoint
import ForMathlib.Compatibility.MemLp
import Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.ClosedAndOpen
import Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.DeRhamEigenbasis
import Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.NonpolarisedIwahoriLifting
import Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.SemistableImpliesDeRham
import Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.RootsOfUnityResidues
section

open scoped TensorProduct Matrix
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace UnipotentCompoundMatrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def SUp {R : Type} [CommRing R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R) : Prop := ∀ a b, b ≤ a → M a b = 0

theorem sup_mul {R : Type} [CommRing R] {m : ℕ} {M M' : Matrix (Fin m) (Fin m) R} (h : SUp M)
    (h' : M'.BlockTriangular id) : SUp (M * M') := by
  intro a b hab
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : c ≤ a
  · rw [h a c hc, zero_mul]
  · replace hc := not_le.1 hc
    rw [h' (show id b < id c from lt_of_le_of_lt hab hc), mul_zero]

theorem blockTriangular_of_strictUpper₂ {R : Type} [CommRing R] {m : ℕ} {M : Matrix (Fin m) (Fin m) R} (h : SUp M) :
    M.BlockTriangular id := fun a b hab => h a b (le_of_lt hab)

theorem sup_pow {R : Type} [CommRing R] {m : ℕ} {M : Matrix (Fin m) (Fin m) R} (h : SUp M) (k : ℕ) :
    SUp (M ^ (k + 1)) := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [pow_succ']; exact sup_mul h (blockTriangular_of_strictUpper₂ ih)

theorem blockTriangular_pow_of_strictUpper {R : Type} [CommRing R] {m : ℕ} {M : Matrix (Fin m) (Fin m) R} (h : SUp M) (k : ℕ) :
    (M ^ k).BlockTriangular id := by
  cases k with
  | zero => rw [pow_zero]; exact Matrix.blockTriangular_one
  | succ k => exact blockTriangular_of_strictUpper₂ (sup_pow h k)

theorem blockTriangular_nexp {R : Type} [CommRing R] {m : ℕ} {M : Matrix (Fin m) (Fin m) R} (h : SUp M) :
    (SemistableCompatibility.nilpotentExp M).BlockTriangular id := by
  unfold SemistableCompatibility.nilpotentExp
  intro a b hab
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Matrix.smul_apply, blockTriangular_pow_of_strictUpper h k hab, smul_zero]

theorem nexp_apply_self_eq_one {R : Type} [CommRing R] {m : ℕ} {M : Matrix (Fin m) (Fin m) R} (h : SUp M)
    (hn : IsNilpotent M) (a : Fin m) :
    SemistableCompatibility.nilpotentExp M a a = 1 := by
  unfold SemistableCompatibility.nilpotentExp
  rw [Matrix.sum_apply]
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  have : Nonempty (Fin m) := ⟨a⟩
  have hpos : 0 < nilpotencyClass M := pos_nilpotencyClass_iff.2 hn
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [Matrix.smul_apply, sup_pow h j a a le_rfl, smul_zero]
  · intro h0; exact absurd (Finset.mem_range.2 hpos) h0

theorem mem_initialSegmentSubset {m i : ℕ} (hi : i ≤ m) (a : Fin m) : a ∈ (SemistableCompatibility.initialSegmentSubset m i hi).1 ↔ a.val < i := by
  simp only [SemistableCompatibility.initialSegmentSubset, Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply]
  constructor
  · rintro ⟨b, rfl⟩; exact b.2
  · intro h; exact ⟨⟨a.val, h⟩, rfl⟩

theorem prod_idem {R ι κ : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (e : ι → R) (a : ι → κ → R)
    (ho : ∀ j j', j ≠ j' → e j * e j' = 0) (hi : ∀ j, e j * e j = e j) (hs : ∑ j, e j = 1) (S : Finset κ) :
    ∏ l ∈ S, ∑ j, e j * a j l = ∑ j, e j * ∏ l ∈ S, a j l := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hs]
  | insert x S hx ih =>
    rw [Finset.prod_insert hx, ih, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j, Finset.prod_insert hx]
    · rw [show e j * a j x * (e j * ∏ l ∈ S, a j l) = (e j * e j) * (a j x * ∏ l ∈ S, a j l) by ring, hi]
    · intro j' _ hj'
      rw [show e j' * a j' x * (e j * ∏ l ∈ S, a j l) = (e j' * e j) * (a j' x * ∏ l ∈ S, a j l) by ring,
        ho j' j hj', zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

theorem n_sup (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) : SUp N := by
  intro a b hab
  rw [hG.mon, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Matrix.smul_apply, Matrix.map_apply, hG.upper j a b hab, map_zero, smul_zero]

theorem strictUpper_smul_monodromy (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (c : BmaxPlusWithCoefficients p (OE E)) : SUp (c • N) := by
  intro a b hab; rw [Matrix.smul_apply, n_sup hG a b hab, smul_zero]

def dA (ε : ZMod F → AinfWithCoefficients p (OE E)) (α : ZMod F → Fin m → OE E) (l : Fin m) : BmaxPlusWithCoefficients p (OE E) :=
  ∑ j, rB p _ (ε j) * BreuilKisin.aB _ (α j l)

theorem a0_diag (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) : δ.A0.val = Matrix.diagonal (dA ε α) := by
  rw [hG.A0]
  ext a b
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab; simp [dA, Matrix.diagonal_apply_eq]
  · simp [hab]

def om (δ : Dat lam (inc (le_refl E))) (i : ℕ) (hi : i ≤ m) : Sub m i → BmaxPlusWithCoefficients p (OE E) :=
  fun s => cmp i δ.P s (SemistableCompatibility.initialSegmentSubset m i hi)

theorem eps_o (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) :
    (∀ j j', j ≠ j' → rB p _ (ε j) * rB p _ (ε j') = 0) ∧ (∀ j, rB p _ (ε j) * rB p _ (ε j) = rB p _ (ε j)) ∧
      ∑ j, rB p _ (ε j) = 1 := by
  have he := hG.eps.idem.map (rB p (OE E))
  refine ⟨fun j j' h => he.ortho h, fun j => (he.idem j).eq, ?_⟩
  simpa using he.complete

end dat

end
end UnipotentCompoundMatrix
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace FrobeniusEigenvalueNonzero
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mul_comm_eq_smul_one_of_nonZeroDivisor {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (P Q : Matrix ι ι R) (u : R)
    (hu : u ∈ nonZeroDivisors R) (h : P * Q = u • 1) : Q * P = u • 1 := by
  have hd : P.det * Q.det = u ^ Fintype.card ι := by
    rw [← Matrix.det_mul, h, Matrix.det_smul, Matrix.det_one, mul_one]
  have hQ : Q.det ∈ nonZeroDivisors R := by
    have := pow_mem hu (Fintype.card ι)
    rw [← hd] at this
    exact (mul_mem_nonZeroDivisors.1 this).2
  have e1 : (Q * P - u • 1) * Q = 0 := by
    rw [sub_mul, Matrix.mul_assoc, h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, sub_self]
  have e2 : (Q * P - u • 1) * (Q * Q.adjugate) = 0 := by rw [← Matrix.mul_assoc, e1, Matrix.zero_mul]
  rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at e2
  have e3 : Q * P - u • 1 = 0 := by
    ext a b
    have := congrFun (congrFun e2 a) b
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
    exact (mem_nonZeroDivisors_iff.1 hQ).1 _ this
  exact sub_eq_zero.1 e3

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

theorem alpha_ne (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (j : ZMod F) (l : Fin m) : α j l ≠ 0 := by
  intro h0
  obtain ⟨ho, hid, hs⟩ := UnipotentCompoundMatrix.eps_o hG
  have h1 : (δ.A0.val * δ.A0⁻¹.val) l l = 1 := by rw [← Units.val_mul, mul_inv_cancel]; simp
  rw [UnipotentCompoundMatrix.a0_diag hG, Matrix.diagonal_mul] at h1
  have h2 : rB p _ (ε j) * UnipotentCompoundMatrix.dA ε α l = 0 := by
    unfold UnipotentCompoundMatrix.dA
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · rw [h0, map_zero, mul_zero, mul_zero]
    · intro j' _ hj'; rw [← mul_assoc, ho j j' (Ne.symm hj'), zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  have h3 : rB p _ (ε j) = 0 := by
    rw [← mul_one (rB p _ (ε j)), ← h1, ← mul_assoc, h2, zero_mul]
  have h4 : ε j = 0 := PadicHodge.completedAinf_to_bmaxPlus_injective (PadicHodge.integers_isCoefficientRing E) (by rw [h3, map_zero])
  have := hG.eps.ne j 1 (by rw [h4, zero_mul])
  exact one_ne_zero this

end dat

end
end FrobeniusEigenvalueNonzero
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace WedgePeriodExistence
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem t_pow_mem_nonZeroDivisors₃ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (k : ℕ) : tB p (OE E) ^ k ∈ nonZeroDivisors (BmaxPlusWithCoefficients p (OE E)) :=
  pow_mem (PadicHodge.max (OE E) (PadicHodge.integers_isCoefficientRing E)).t_nzd k

end
end WedgePeriodExistence
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge Polynomial

namespace PeriodModule
namespace DualNumberEvaluation₂
noncomputable section

def evD (R : Type) [CommRing R] : R[X] →+* DualNumber R :=
  eval₂RingHom (TrivSqZeroExt.inlHom R R) DualNumber.eps

theorem dualEval_C {R : Type} [CommRing R] (a : R) : evD R (C a) = TrivSqZeroExt.inl a := by
  simp [evD]

theorem dualEval_X {R : Type} [CommRing R] : evD R X = DualNumber.eps := by
  simp [evD]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
theorem nexp_eps_smul_eq_one_add {p : ℕ} [Fact p.Prime] (hE : SemistableCompatibility.T.NilpotentExpLaws p) {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    SemistableCompatibility.nilpotentExp ((DualNumber.eps : DualNumber R) • M.map (TrivSqZeroExt.inlHom R R)) =
      1 + (DualNumber.eps : DualNumber R) • M.map (TrivSqZeroExt.inlHom R R) := by
  have h2 : ((DualNumber.eps : DualNumber R) • M.map (TrivSqZeroExt.inlHom R R)) ^ 2 = 0 := by
    rw [_root_.smul_pow, pow_two (DualNumber.eps : DualNumber R), DualNumber.eps_mul_eps, zero_smul]
  rw [hE.sum _ n 2 _ h2, Finset.sum_range_succ, Finset.sum_range_one]
  simp

end
end DualNumberEvaluation₂
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin Polynomial

namespace PeriodModule
namespace CompoundDualStructure
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {H : Subgroup (Γ p)}
  {ρ₀ : Γ p → GL (Fin m) (OE E)}

omit [FiniteDimensional ℚ_[p] E] in
theorem fS (hE : SemistableCompatibility.T.NilpotentExpLaws p) (i : ℕ) : IsUnit ((i.factorial : ℕ) : SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) := by
  simpa using (hE.facB (OE E) i).1.map (C : BmaxPlusWithCoefficients p (OE E) →+* SemistableCompatibility.SemistablePeriodRing₂ p (OE E))

def pT (δ : Dat lam (inc (le_refl E))) (N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))) :
    Matrix (Fin m) (Fin m) (SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) := δ.P.map C * SemistableCompatibility.nilpotentExp (-((X : SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) • N.map C))

def qT (δ : Dat lam (inc (le_refl E))) (N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))) :
    Matrix (Fin m) (Fin m) (SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) := SemistableCompatibility.nilpotentExp ((X : SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) • N.map C) * δ.Q.map C

theorem periodMatrixMul_T (hE : SemistableCompatibility.T.NilpotentExpLaws p) (hn : IsNilpotent N) :
    pT δ N * qT δ N = SemistableCompatibility.tSp p (OE E) ^ δ.c • (1 : Matrix (Fin m) (Fin m) _) := by
  have nS : IsNilpotent (N.map (C : BmaxPlusWithCoefficients p (OE E) →+* SemistableCompatibility.SemistablePeriodRing₂ p (OE E))) := hn.map C.mapMatrix
  unfold pT qT
  rw [mul_assoc, ← mul_assoc (SemistableCompatibility.nilpotentExp _), ← neg_smul, SemistableCompatibility.HodgeTateWeightsRealisation.nilpotentExp_neg_smul_mul_smul hE (fS hE) nS, one_mul,
    ← Matrix.map_mul, δ.PQ, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _), map_pow]

omit [FiniteDimensional ℚ_[p] E] in
theorem map_C_mulVec_C {ι : Type} [Fintype ι] (M : Matrix ι ι (BmaxPlusWithCoefficients p (OE E))) (w : ι → BmaxPlusWithCoefficients p (OE E)) :
    M.map (C : BmaxPlusWithCoefficients p (OE E) →+* SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) *ᵥ (fun s => C (w s)) = fun s => C ((M *ᵥ w) s) := by
  funext s; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

end

end
end CompoundDualStructure
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin Polynomial

namespace PeriodModule
namespace TwistedInvariantColumn
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem gSp_mulVec_eq_pow_add_sub_smul {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {ι : Type} [Fintype ι] [DecidableEq ι]
    (cP cQ : Matrix ι ι (SemistableCompatibility.SemistablePeriodRing₂ p (OE E))) (c' d a : ℕ) (had : a ≤ c' + d)
    (h : cP * cQ = SemistableCompatibility.tSp p (OE E) ^ c' • (1 : Matrix ι ι _)) (V : Matrix ι ι (SemistableCompatibility.SemistablePeriodRing₂ p (OE E))) (g : Γ p)
    (hP : V * cP.map (SemistableCompatibility.galoisActionPolynomial _ g) = (C (W.zB p (OE E) (chi g)) ^ a) • cP) (v : ι → SemistableCompatibility.SemistablePeriodRing₂ p (OE E))
    (hv : V *ᵥ (fun s => SemistableCompatibility.galoisActionPolynomial _ g (v s)) = (C (W.zB p (OE E) (chi g)) ^ d) • v) :
    (fun s => SemistableCompatibility.galoisActionPolynomial _ g ((cQ *ᵥ v) s)) = (C (W.zB p (OE E) (chi g)) ^ (c' + d - a)) • (cQ *ᵥ v) := by
  have ht : SemistableCompatibility.tSp p (OE E) ^ c' ∈ nonZeroDivisors (SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) := SemistableCompatibility.AdmissibleWeightRange.t_pow_mem_nonZeroDivisors c'
  have hqp := FrobeniusEigenvalueNonzero.mul_comm_eq_smul_one_of_nonZeroDivisor _ _ _ ht h
  set z := C (W.zB p (OE E) (chi g))
  have hz : IsUnit z := ((Units.isUnit (cyclotomicCharacter (Qp p) p g.toRingEquiv)).map (W.zB p (OE E))).map C
  have e1 : (z ^ a) • (cP *ᵥ (fun s => SemistableCompatibility.galoisActionPolynomial _ g ((cQ *ᵥ v) s))) = (z ^ (c' + d) * SemistableCompatibility.tSp p (OE E) ^ c') • v := by
    have a1 : (fun s => SemistableCompatibility.galoisActionPolynomial _ g ((cQ *ᵥ v) s)) = cQ.map (SemistableCompatibility.galoisActionPolynomial _ g) *ᵥ fun s => SemistableCompatibility.galoisActionPolynomial _ g (v s) := by
      funext s; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
    have a2 : cP.map (SemistableCompatibility.galoisActionPolynomial _ g) * cQ.map (SemistableCompatibility.galoisActionPolynomial _ g) = (z ^ c' * SemistableCompatibility.tSp p (OE E) ^ c') • (1 : Matrix ι ι _) := by
      rw [← Matrix.map_mul, h]; ext a b
      by_cases hab : a = b
      · subst hab; simp [z, SemistableCompatibility.AdmissibleWeightRange.galoisActionPolynomial_t_pow]
      · simp [hab]
    rw [← Matrix.smul_mulVec, ← hP, a1, Matrix.mulVec_mulVec, Matrix.mul_assoc, a2,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec, hv, smul_smul, pow_add]
    ring_nf
  have e2 : (z ^ a) • (cP *ᵥ ((z ^ (c' + d - a)) • (cQ *ᵥ v))) = (z ^ (c' + d) * SemistableCompatibility.tSp p (OE E) ^ c') • v := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, h, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, smul_smul,
      ← pow_add, Nat.add_sub_cancel' had]
  set D := (fun s => SemistableCompatibility.galoisActionPolynomial _ g ((cQ *ᵥ v) s)) - (z ^ (c' + d - a)) • (cQ *ᵥ v) with hD
  have e3' : (z ^ a) • (cP *ᵥ D) = 0 := by rw [hD, Matrix.mulVec_sub, smul_sub, e1, e2, sub_self]
  have e3 : (z ^ a) • (cQ *ᵥ (cP *ᵥ D)) = 0 := by rw [← Matrix.mulVec_smul, e3', Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, hqp, Matrix.smul_mulVec, Matrix.one_mulVec] at e3
  funext s
  have e4 := congrFun e3 s
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at e4
  have e5 : SemistableCompatibility.tSp p (OE E) ^ c' * (SemistableCompatibility.galoisActionPolynomial _ g ((cQ *ᵥ v) s) - z ^ (c' + d - a) * (cQ *ᵥ v) s) = 0 :=
    (hz.pow a).mul_right_eq_zero.1 e4
  have := (mem_nonZeroDivisors_iff.1 ht).1 _ e5
  rw [sub_eq_zero] at this
  rw [this, Pi.smul_apply, smul_eq_mul]

theorem exists_column_eq_t_pow_mul (hI : SemistableCompatibility.T.PeriodInvariants₂ p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : PadicCoeffField p} (hK : FiniteDimensional ℚ_[p] K) (cP cQ : Matrix ι ι (SemistableCompatibility.SemistablePeriodRing₂ p (OE E))) (c' d a : ℕ)
    (had : a ≤ c' + d)
    (h : cP * cQ = SemistableCompatibility.tSp p (OE E) ^ c' • (1 : Matrix ι ι _)) (V : Γ p → Matrix ι ι (SemistableCompatibility.SemistablePeriodRing₂ p (OE E)))
    (hP : ∀ g ∈ K.fixingSubgroup, V g * cP.map (SemistableCompatibility.galoisActionPolynomial _ g) = (C (W.zB p (OE E) (chi g)) ^ a) • cP)
    (v : ι → SemistableCompatibility.SemistablePeriodRing₂ p (OE E))
    (hv : ∀ g ∈ K.fixingSubgroup, V g *ᵥ (fun s => SemistableCompatibility.galoisActionPolynomial _ g (v s)) = (C (W.zB p (OE E) (chi g)) ^ d) • v) :
    ∀ s, ∃ b ∈ K0 (OE E) K, (cQ *ᵥ v) s = C (tB p (OE E) ^ (c' + d - a) * b) := by
  have ff : FF p (OE E) := ⟨inferInstance, inferInstance⟩
  intro s
  refine hI.inv (OE E) K (c' + d - a) _ ff hK fun g hg => ?_
  exact congrFun (gSp_mulVec_eq_pow_add_sub_smul cP cQ c' d a had h (V g) g (hP g hg) v (hv g hg)) s

end
end TwistedInvariantColumn
end PeriodModule
end

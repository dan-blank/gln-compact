import Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.CompoundMatrices
import Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.BlockCompoundMatrix
import Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.TorsionFreeQuotient
section

open scoped TensorProduct Matrix Kronecker
open PadicHodge BreuilKisin Polynomial

namespace PeriodModule
namespace AdjointKroneckerProduct
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def mat {R : Type} {m : ℕ} (x : Fin m × Fin m → R) : Matrix (Fin m) (Fin m) R := fun i j => x (i, j)

theorem kron_mulVec {R : Type} [CommRing R] {m : ℕ} (A B : Matrix (Fin m) (Fin m) R) (x : Fin m × Fin m → R)
    (i j : Fin m) : ((A ⊗ₖ Bᵀ) *ᵥ x) (i, j) = (A * mat x * B) i j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.mul_apply, mat,
    Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem kron_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ} (A B : Matrix (Fin m) (Fin m) R) :
    (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by
  ext a b; simp [Matrix.kroneckerMap_apply]

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {H : Subgroup (Γ p)}
  {ρ₀ : Γ p → GL (Fin m) (OE E)}

theorem gq (hE : SemistableCompatibility.T.NilpotentExpLaws p) (hI : SemistableCompatibility.T.PeriodInvariants₂ p) (hN : SemistableCompatibility.GalN δ N H ρ₀) (g : Γ p) (hg : g ∈ H) :
    (CompoundDualStructure.qT δ N).map (SemistableCompatibility.galoisActionPolynomial _ g) =
      (C (W.zB p (OE E) (chi g)) ^ δ.c) • (CompoundDualStructure.qT δ N * (ρ₀ g).val.map (SemistableCompatibility.coeffToPolynomialPeriods p (OE E))) := by
  have hInv := hI.ofN (OE E) H m m ρ₀ δ.P N hN.mon.nil hN.fixN hN.inv g hg
  have hpq := CompoundDualStructure.periodMatrixMul_T (δ := δ) hE hN.mon.nil
  have ht : SemistableCompatibility.tSp p (OE E) ^ δ.c ∈ nonZeroDivisors (SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) := SemistableCompatibility.AdmissibleWeightRange.t_pow_mem_nonZeroDivisors δ.c
  have hqp := FrobeniusEigenvalueNonzero.mul_comm_eq_smul_one_of_nonZeroDivisor _ _ _ ht hpq
  have e1 : (CompoundDualStructure.pT δ N).map (SemistableCompatibility.galoisActionPolynomial _ g) * (CompoundDualStructure.qT δ N).map (SemistableCompatibility.galoisActionPolynomial _ g) =
      (C (W.zB p (OE E) (chi g)) ^ δ.c * SemistableCompatibility.tSp p (OE E) ^ δ.c) • (1 : Matrix (Fin m) (Fin m) _) := by
    rw [← Matrix.map_mul, hpq]; ext a b
    by_cases hab : a = b
    · subst hab; simp [SemistableCompatibility.AdmissibleWeightRange.galoisActionPolynomial_t_pow]
    · simp [hab]
  have e2 : CompoundDualStructure.pT δ N * ((CompoundDualStructure.qT δ N).map (SemistableCompatibility.galoisActionPolynomial _ g) -
      (C (W.zB p (OE E) (chi g)) ^ δ.c) • (CompoundDualStructure.qT δ N * (ρ₀ g).val.map (SemistableCompatibility.coeffToPolynomialPeriods p (OE E)))) = 0 := by
    have e3 : CompoundDualStructure.pT δ N * (CompoundDualStructure.qT δ N).map (SemistableCompatibility.galoisActionPolynomial _ g) =
        (C (W.zB p (OE E) (chi g)) ^ δ.c * SemistableCompatibility.tSp p (OE E) ^ δ.c) • (ρ₀ g).val.map (SemistableCompatibility.coeffToPolynomialPeriods p (OE E)) := by
      have : CompoundDualStructure.pT δ N = (ρ₀ g).val.map (SemistableCompatibility.coeffToPolynomialPeriods p (OE E)) * (CompoundDualStructure.pT δ N).map (SemistableCompatibility.galoisActionPolynomial _ g) := hInv.symm
      conv_lhs => rw [this]
      rw [Matrix.mul_assoc, e1, Matrix.mul_smul, Matrix.mul_one]
    rw [Matrix.mul_sub, e3, Matrix.mul_smul, ← Matrix.mul_assoc, hpq, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      sub_self]
  have e4 := congrArg (CompoundDualStructure.qT δ N * ·) e2
  rw [← Matrix.mul_assoc, hqp, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_zero] at e4
  refine Matrix.ext fun a b => ?_
  have e5 := congrFun (congrFun e4 a) b
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at e5
  exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff.1 ht).1 _ e5)

end dat

end
end AdjointKroneckerProduct
end PeriodModule
end
section

open scoped TensorProduct Matrix Kronecker
open PadicHodge BreuilKisin Polynomial

namespace PeriodModule
namespace DualExponentialConjugation
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem dual_conj {R : Type} [CommRing R] {m : ℕ} (A Y : Matrix (Fin m) (Fin m) R) :
    (1 + (DualNumber.eps : DualNumber R) • A.map (TrivSqZeroExt.inlHom R R)) * Y.map (TrivSqZeroExt.inlHom R R) *
      (1 + (DualNumber.eps : DualNumber R) • (-A).map (TrivSqZeroExt.inlHom R R)) =
    Y.map (TrivSqZeroExt.inlHom R R) + (DualNumber.eps : DualNumber R) • (A * Y - Y * A).map (TrivSqZeroExt.inlHom R R) := by
  have e0 : (DualNumber.eps : DualNumber R) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
  set D : DualNumber R := DualNumber.eps
  set f := TrivSqZeroExt.inlHom R R
  have hn : (-A).map f = -A.map f := Matrix.ext fun a b => by simp
  have key : ∀ (S : Type) [CommRing S] (d : S) (P Q : Matrix (Fin m) (Fin m) S), d * d = 0 →
      (1 + d • P) * Q * (1 + d • -P) = Q + d • (P * Q - Q * P) := by
    intro S _ d P Q h0
    have h1 : (1 + d • P) * Q = Q + d • (P * Q) := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    rw [h1, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_neg, Matrix.add_mul, Matrix.smul_mul,
      smul_neg, smul_add, smul_smul d d, h0, zero_smul, add_zero, smul_sub]
    abel
  rw [hn, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul]
  exact key (DualNumber R) D (A.map f) (Y.map f) e0

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {H : Subgroup (Γ p)}
  {ρ₀ : Γ p → GL (Fin m) (OE E)}

omit [FiniteDimensional ℚ_[p] E] in
theorem ev_exp (hE : SemistableCompatibility.T.NilpotentExpLaws p) (hn : IsNilpotent N) (a : SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) (c : DualNumber (BmaxPlusWithCoefficients p (OE E)))
    (hc : DualNumberEvaluation₂.evD _ a = c) (M : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))) (hM : c • N.map (TrivSqZeroExt.inlHom (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E))) =
      (DualNumber.eps : DualNumber (BmaxPlusWithCoefficients p (OE E))) • M.map (TrivSqZeroExt.inlHom (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E)))) :
    (SemistableCompatibility.nilpotentExp (a • N.map C)).map (DualNumberEvaluation₂.evD _) = 1 + (DualNumber.eps : DualNumber (BmaxPlusWithCoefficients p (OE E))) •
      M.map (TrivSqZeroExt.inlHom (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E))) := by
  have nS : IsNilpotent (N.map (C : BmaxPlusWithCoefficients p (OE E) →+* SemistableCompatibility.SemistablePeriodRing₂ p (OE E))) := hn.map C.mapMatrix
  have e : N.map (⇑(DualNumberEvaluation₂.evD (BmaxPlusWithCoefficients p (OE E))) ∘ ⇑(C : BmaxPlusWithCoefficients p (OE E) →+* SemistableCompatibility.SemistablePeriodRing₂ p (OE E))) =
      N.map (TrivSqZeroExt.inlHom (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E))) := by
    refine Matrix.ext fun a b => ?_; simp [DualNumberEvaluation₂.dualEval_C]
  rw [SemistableCompatibility.HodgeTateWeightsRealisation.nilpotentExp_smul_map hE _ (CompoundDualStructure.fS hE) nS, hc, Matrix.map_map, e, hM, DualNumberEvaluation₂.nexp_eps_smul_eq_one_add hE]

end dat

end
end DualExponentialConjugation
end PeriodModule
end
section

open scoped TensorProduct Matrix Kronecker
open PadicHodge BreuilKisin Polynomial

namespace PeriodModule
namespace AdjointTwistedInvariance
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {H : Subgroup (Γ p)}
  {ρ₀ : Γ p → GL (Fin m) (OE E)}

omit [FiniteDimensional ℚ_[p] E] in
theorem cyclotomicTwist_adjoint_map (h : Γ p) :
    (cyclotomicTwist₂ 1 (adR ρ₀) h).map (BreuilKisin.aB (p := p) (OE E)) = W.zB p (OE E) (chi h) •
      ((ρ₀ h).val.map (BreuilKisin.aB (p := p) (OE E)) ⊗ₖ ((ρ₀ h)⁻¹.val.map (BreuilKisin.aB (p := p) (OE E)))ᵀ) := by
  unfold cyclotomicTwist₂ adR
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, BreuilKisin.CoefficientPeriodRings.aB_alg, zpow_one]
  rfl

omit [FiniteDimensional ℚ_[p] E] in
theorem eigenvector_adj (g' : ℕ) (x : Fin m × Fin m → BmaxPlusWithCoefficients p (OE E)) (h : Γ p)
    (hx : (cyclotomicTwist₂ 1 (adR ρ₀) h).map (BreuilKisin.aB _) *ᵥ (fun s => BreuilKisin.gB _ h (x s)) = W.zB p (OE E) (chi h) ^ g' • x) :
    ((ρ₀ h).val.map (BreuilKisin.aB (p := p) (OE E)) ⊗ₖ ((ρ₀ h)⁻¹.val.map (BreuilKisin.aB (p := p) (OE E)))ᵀ) *ᵥ
      (fun s => BreuilKisin.gB _ h (tB p (OE E) * x s)) = W.zB p (OE E) (chi h) ^ g' • (fun s => tB p (OE E) * x s) := by
  rw [cyclotomicTwist_adjoint_map, Matrix.smul_mulVec] at hx
  have e1 : (fun s => BreuilKisin.gB _ h (tB p (OE E) * x s)) =
      (W.zB p (OE E) (chi h) * tB p (OE E)) • fun s => BreuilKisin.gB _ h (x s) := by
    funext s; rw [map_mul, Pi.smul_apply, smul_eq_mul]
    rw [show BreuilKisin.gB (p := p) (OE E) h (tB p (OE E)) = W.zB p (OE E) (chi h) * tB p (OE E) from W.σ_t h]
  rw [e1, Matrix.mulVec_smul, mul_comm, ← smul_smul, hx]
  funext s; simp only [Pi.smul_apply, smul_eq_mul]; ring

def yA (δ : Dat lam (inc (le_refl E))) (x : Fin m × Fin m → BmaxPlusWithCoefficients p (OE E)) : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E)) :=
  δ.Q * AdjointKroneckerProduct.mat (fun s => tB p (OE E) * x s) * δ.P

theorem adj_y (hE : SemistableCompatibility.T.NilpotentExpLaws p) (hI : SemistableCompatibility.T.PeriodInvariants₂ p) (hN : SemistableCompatibility.GalN δ N H ρ₀) (g' : ℕ) (x : Fin m × Fin m → BmaxPlusWithCoefficients p (OE E))
    (hx : ∀ h ∈ H, (cyclotomicTwist₂ 1 (adR ρ₀) h).map (BreuilKisin.aB _) *ᵥ (fun s => BreuilKisin.gB _ h (x s)) = W.zB p (OE E) (chi h) ^ g' • x) :
    N * yA δ x = yA δ x * N ∧
      (∀ h ∈ H, ∀ a b, BreuilKisin.gB _ h (yA δ x a b) = W.zB p (OE E) (chi h) ^ (δ.c + g') * yA δ x a b) ∧
      ∀ a b, ∃ bb, yA δ x a b = tB p (OE E) ^ (δ.c + g') * bb := by
  obtain ⟨K, hK, hKH⟩ := SemistableCompatibility.RootsOfUnityResidueClasses.open_fix hN.op
  set pT := CompoundDualStructure.pT δ N
  set qT := CompoundDualStructure.qT δ N
  have hpq : pT * qT = SemistableCompatibility.tSp p (OE E) ^ δ.c • (1 : Matrix (Fin m) (Fin m) _) := CompoundDualStructure.periodMatrixMul_T hE hN.mon.nil
  set cP := pT ⊗ₖ qTᵀ with hcP
  set cQ := qT ⊗ₖ pTᵀ with hcQ
  have hPQ : cP * cQ = SemistableCompatibility.tSp p (OE E) ^ (2 * δ.c) • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) _) := by
    rw [hcP, hcQ, ← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, hpq, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul, ← pow_add, two_mul]
  set V : Γ p → Matrix (Fin m × Fin m) (Fin m × Fin m) (SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) := fun g =>
    ((ρ₀ g).val.map (BreuilKisin.aB (p := p) (OE E)) ⊗ₖ ((ρ₀ g)⁻¹.val.map (BreuilKisin.aB (p := p) (OE E)))ᵀ).map C with hV
  have hInv := hI.ofN (OE E) H m m ρ₀ δ.P N hN.mon.nil hN.fixN hN.inv
  have hP : ∀ g ∈ H, V g * cP.map (SemistableCompatibility.galoisActionPolynomial _ g) = (C (W.zB p (OE E) (chi g)) ^ δ.c) • cP := fun g hg => by
    have e1 : (ρ₀ g).val.map (SemistableCompatibility.coeffToPolynomialPeriods p (OE E)) * pT.map (SemistableCompatibility.galoisActionPolynomial _ g) = pT := hInv g hg
    have e2 := AdjointKroneckerProduct.gq hE hI hN g hg
    have e3 : (ρ₀ g).val.map (SemistableCompatibility.coeffToPolynomialPeriods p (OE E)) * (ρ₀ g)⁻¹.val.map (SemistableCompatibility.coeffToPolynomialPeriods p (OE E)) = 1 := by
      rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    have e4 : qT.map (SemistableCompatibility.galoisActionPolynomial _ g) * (ρ₀ g)⁻¹.val.map (SemistableCompatibility.coeffToPolynomialPeriods p (OE E)) = (C (W.zB p (OE E) (chi g)) ^ δ.c) • qT := by
      rw [e2, Matrix.smul_mul, Matrix.mul_assoc, e3, Matrix.mul_one]
    have e5 : V g = (ρ₀ g).val.map (SemistableCompatibility.coeffToPolynomialPeriods p (OE E)) ⊗ₖ ((ρ₀ g)⁻¹.val.map (SemistableCompatibility.coeffToPolynomialPeriods p (OE E)))ᵀ := by
      rw [hV]; simp only; rw [AdjointKroneckerProduct.kron_map, Matrix.transpose_map, Matrix.map_map, Matrix.map_map]; rfl
    rw [e5, hcP, AdjointKroneckerProduct.kron_map, Matrix.transpose_map, ← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, e4, e1,
      Matrix.transpose_smul, Matrix.kronecker_smul]
  set v : Fin m × Fin m → SemistableCompatibility.SemistablePeriodRing₂ p (OE E) := fun s => C (tB p (OE E) * x s) with hv'
  have hv : ∀ g ∈ H, V g *ᵥ (fun s => SemistableCompatibility.galoisActionPolynomial _ g (v s)) = (C (W.zB p (OE E) (chi g)) ^ g') • v := fun g hg => by
    have e1 : (fun s => SemistableCompatibility.galoisActionPolynomial _ g (v s)) = fun s => C (BreuilKisin.gB _ g (tB p (OE E) * x s)) := by
      funext s; simp [hv', SemistableCompatibility.galoisActionPolynomial]
    rw [e1, hV]; simp only
    rw [CompoundDualStructure.map_C_mulVec_C, eigenvector_adj g' x g (hx g hg)]
    funext s; simp [hv', map_mul, map_pow]
  have hw := TwistedInvariantColumn.exists_column_eq_t_pow_mul hI hK cP cQ (2 * δ.c) g' δ.c (by omega) hPQ V (fun g hg => hP g (hKH hg)) v
    (fun g hg => hv g (hKH hg))
  have hgw := fun g hg => TwistedInvariantColumn.gSp_mulVec_eq_pow_add_sub_smul cP cQ (2 * δ.c) g' δ.c (by omega) hPQ (V g) g (hP g hg) v (hv g hg)
  have hexp : 2 * δ.c + g' - δ.c = δ.c + g' := by omega
  rw [hexp] at hw hgw
  have hmat : ∀ i j, (cQ *ᵥ v) (i, j) = (qT * AdjointKroneckerProduct.mat v * pT) i j := fun i j => AdjointKroneckerProduct.kron_mulVec qT pT v i j
  have hY : qT * AdjointKroneckerProduct.mat v * pT = SemistableCompatibility.nilpotentExp ((X : SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) • N.map C) * (yA δ x).map C *
      SemistableCompatibility.nilpotentExp ((-X : SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) • N.map C) := by
    have e1 : AdjointKroneckerProduct.mat v = (AdjointKroneckerProduct.mat (fun s => tB p (OE E) * x s)).map C := Matrix.ext fun a b => rfl
    simp only [qT, pT, CompoundDualStructure.qT, CompoundDualStructure.pT, yA, e1, Matrix.map_mul, neg_smul, Matrix.mul_assoc]
  have hn := hN.mon.nil
  have hev : (qT * AdjointKroneckerProduct.mat v * pT).map (DualNumberEvaluation₂.evD _) =
      (yA δ x).map (TrivSqZeroExt.inlHom (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E))) +
        (DualNumber.eps : DualNumber (BmaxPlusWithCoefficients p (OE E))) • (N * yA δ x - yA δ x * N).map
          (TrivSqZeroExt.inlHom (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E))) := by
    rw [hY, Matrix.map_mul, Matrix.map_mul, DualExponentialConjugation.ev_exp hE hn X _ DualNumberEvaluation₂.dualEval_X N rfl,
      DualExponentialConjugation.ev_exp hE hn (-X) (-DualNumber.eps) (by rw [map_neg, DualNumberEvaluation₂.dualEval_X]) (-N)
        (Matrix.ext fun a b => by simp), Matrix.map_map]
    have e2 : (yA δ x).map (⇑(DualNumberEvaluation₂.evD (BmaxPlusWithCoefficients p (OE E))) ∘ ⇑(C : BmaxPlusWithCoefficients p (OE E) →+* SemistableCompatibility.SemistablePeriodRing₂ p (OE E))) =
        (yA δ x).map (TrivSqZeroExt.inlHom (BmaxPlusWithCoefficients p (OE E)) (BmaxPlusWithCoefficients p (OE E))) :=
      Matrix.ext fun a b => by simp [DualNumberEvaluation₂.dualEval_C]
    rw [e2, DualExponentialConjugation.dual_conj]
  have key : ∀ i j, ∃ b, yA δ x i j = tB p (OE E) ^ (δ.c + g') * b ∧ (N * yA δ x - yA δ x * N) i j = 0 ∧
      (cQ *ᵥ v) (i, j) = C (yA δ x i j) := by
    intro i j
    obtain ⟨b, -, hb⟩ := hw (i, j)
    have e3 := congrArg (fun M => M i j) hev
    simp only [Matrix.map_apply] at e3
    rw [← hmat, hb, DualNumberEvaluation₂.dualEval_C] at e3
    have f1 := congrArg TrivSqZeroExt.fst e3
    have f2 := congrArg TrivSqZeroExt.snd e3
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps,
      TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, zero_mul, add_zero, zero_add,
      smul_zero, smul_eq_mul, mul_one, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul] at f1 f2
    refine ⟨b, f1.symm, f2.symm, ?_⟩
    rw [hb, f1]
  refine ⟨?_, fun h hh a b => ?_, fun a b => ?_⟩
  · refine Matrix.ext fun i j => ?_
    obtain ⟨-, -, e, -⟩ := key i j
    exact sub_eq_zero.1 e
  · obtain ⟨-, -, -, e⟩ := key a b
    have e4 := congrFun (hgw h hh) (a, b)
    rw [Pi.smul_apply, smul_eq_mul, e] at e4
    simp only [SemistableCompatibility.galoisActionPolynomial, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply] at e4
    rw [← C_pow, ← C_mul] at e4
    exact C_injective e4
  · obtain ⟨bb, e, -, -⟩ := key a b
    exact ⟨bb, e⟩

end dat

end
end AdjointTwistedInvariance
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin

namespace PeriodModule
namespace PeriodQuotientInjectivity
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

abbrev IdempotentComplementIdeal (ε : ZMod F → AinfWithCoefficients p (OE E)) (j : ZMod F) : Ideal (BmaxPlusWithCoefficients p (OE E)) := Ideal.span {1 - rB p _ (ε j)}

omit [FiniteDimensional ℚ_[p] E] in
theorem q_self (j : ZMod F) : Ideal.Quotient.mk (IdempotentComplementIdeal ε j) (rB p _ (ε j)) = 1 := by
  rw [← map_one (Ideal.Quotient.mk (IdempotentComplementIdeal ε j)), Ideal.Quotient.eq]
  rw [show rB p _ (ε j) - 1 = -(1 - rB p _ (ε j)) by ring]
  exact neg_mem (Ideal.subset_span rfl)

theorem q_other (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (j k : ZMod F) (hk : k ≠ j) :
    Ideal.Quotient.mk (IdempotentComplementIdeal ε j) (rB p _ (ε k)) = 0 := by
  obtain ⟨ho, -, -⟩ := UnipotentCompoundMatrix.eps_o hG
  rw [← mul_one (Ideal.Quotient.mk (IdempotentComplementIdeal ε j) (rB p _ (ε k))), ← q_self j, ← map_mul, ho k j hk, map_zero]

theorem q_sum (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (j : ZMod F) (a : ZMod F → OE E) :
    Ideal.Quotient.mk (IdempotentComplementIdeal ε j) (∑ k, rB p _ (ε k) * BreuilKisin.aB (p := p) _ (a k)) =
      Ideal.Quotient.mk (IdempotentComplementIdeal ε j) (BreuilKisin.aB (p := p) _ (a j)) := by
  rw [map_sum, Finset.sum_eq_single j]
  · rw [map_mul, q_self, one_mul]
  · intro k _ hk; rw [map_mul, q_other hG j k hk, zero_mul]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem q_inj (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (j : ZMod F) (u : OE E)
    (h : Ideal.Quotient.mk (IdempotentComplementIdeal ε j) (BreuilKisin.aB (p := p) _ u) = 0) : u = 0 := by
  obtain ⟨-, hid, -⟩ := UnipotentCompoundMatrix.eps_o hG
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h
  obtain ⟨c, hc⟩ := h
  have e1 : rB p _ (ε j) * BreuilKisin.aB (p := p) _ u = 0 := by
    rw [← hc, show rB p _ (ε j) * (c * (1 - rB p _ (ε j))) = c * (rB p _ (ε j) - rB p _ (ε j) * rB p _ (ε j)) by ring,
      hid, sub_self, mul_zero]
  have e2 : rB p _ (ε j * aR p _ u) = 0 := by rw [map_mul]; exact e1
  have e3 : ε j * aR p _ u = 0 := PadicHodge.completedAinf_to_bmaxPlus_injective (PadicHodge.integers_isCoefficientRing E) (by rw [e2, map_zero])
  exact hG.eps.ne j u e3

theorem q_aB_inj (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (j : ZMod F) (u v : OE E)
    (h : Ideal.Quotient.mk (IdempotentComplementIdeal ε j) (BreuilKisin.aB (p := p) _ u) = Ideal.Quotient.mk (IdempotentComplementIdeal ε j) (BreuilKisin.aB (p := p) _ v)) :
    u = v := by
  rw [← sub_eq_zero]
  apply q_inj hG j
  rw [map_sub, map_sub, h, sub_self]

end dat

end
end PeriodQuotientInjectivity
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin Polynomial

namespace PeriodModule
namespace CompoundMatrixDerivative
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_mul_eq_p_pow {E : PadicCoeffField p} (a : OE E) (ha : a ≠ 0) : ∃ (K : ℕ) (q : OE E), a * q = (p : OE E) ^ K := by
  have ha' : ((a : OE E) : Qp p) ≠ 0 := fun h => ha (Subtype.ext h)
  have hpos : 0 < ‖((a : OE E) : Qp p)‖ := norm_pos_iff.2 ha'
  have hp1 : ‖(p : Qp p)‖ < 1 := by
    have : (p : Qp p) = ((p : ℚ_[p]) : Qp p) := by simp
    rw [this, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hpos hp1
  have hm : (p : Qp p) ∈ E := by
    have := E.algebraMap_mem (p : ℚ_[p]); simpa using this
  refine ⟨K, ⟨⟨(p : Qp p) ^ K / (a : Qp p), E.div_mem (pow_mem hm K) a.2.1, ?_⟩, ?_⟩⟩
  · rw [norm_div, norm_pow, div_le_one hpos]; exact hK.le
  · apply Subtype.ext
    change (a : Qp p) * ((p : Qp p) ^ K / (a : Qp p)) = ((p : OE E) : Qp p) ^ K
    push_cast
    field_simp

end
end CompoundMatrixDerivative
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin Polynomial

namespace PeriodModule
namespace InitialSubsetSupport
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

theorem phi_eps (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (k : ZMod F) :
    BreuilKisin.fB (p := p) _ (rB p _ (ε k)) = rB p _ (ε (k + 1)) := by
  rw [show BreuilKisin.fB (p := p) (OE E) = (mφ p (OE E)).B from rfl, Mor.morphism_map_toBmax, hG.eps.phi k]

end dat

end
end InitialSubsetSupport
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin

namespace PeriodModule
namespace CharacterUntwisting
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cyc_aB {E : PadicCoeffField p} (h : Γ p) :
    BreuilKisin.aB (p := p) (OE E) ((DiagonalSubsetCharacters.integralCyclotomicCharacter E h : (OE E)ˣ) : OE E) = W.zB p (OE E) (chi h) :=
  BreuilKisin.CoefficientPeriodRings.aB_alg _

end
end CharacterUntwisting
end PeriodModule
end

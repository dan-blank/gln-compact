import Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.KroneckerProducts
import Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.BasePoint
import Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.BlockCompoundMatrix
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin

namespace PeriodModule
namespace WedgePeriodFrobenius
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

theorem a0_phiQ (δ : Dat lam (inc (le_refl E))) :
    δ.A0.val * δ.Q.map (BreuilKisin.fB (p := p) _) = (p : BmaxPlusWithCoefficients p (OE E)) ^ δ.c • δ.Q := by
  have ht := WedgePeriodExistence.t_pow_mem_nonZeroDivisors₃ E δ.c
  have hqp := FrobeniusEigenvalueNonzero.mul_comm_eq_smul_one_of_nonZeroDivisor _ _ _ ht δ.PQ
  have e1 : δ.P.map (BreuilKisin.fB (p := p) _) * δ.Q.map (BreuilKisin.fB (p := p) _) =
      ((p : BmaxPlusWithCoefficients p (OE E)) ^ δ.c * tB p (OE E) ^ δ.c) • (1 : Matrix (Fin m) (Fin m) _) := by
    rw [← Matrix.map_mul, δ.PQ, SemistableCompatibility.FixedPeriodUnit.map_smul_one_matrix, map_pow, show BreuilKisin.fB (p := p) (OE E) = (mφ p (OE E)).B from rfl,
      PadicHodge.t_phi, mul_pow]
  rw [show BreuilKisin.fB (p := p) (OE E) = (mφ p (OE E)).B from rfl] at e1
  rw [δ.phi, Matrix.mul_assoc] at e1
  have e2 := congrArg (δ.Q * ·) e1
  simp only [← Matrix.mul_assoc, hqp, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at e2
  ext a b
  have e3 := congrFun (congrFun e2 a) b
  simp only [Matrix.smul_apply, smul_eq_mul] at e3
  rw [Matrix.smul_apply, smul_eq_mul]
  rw [show BreuilKisin.fB (p := p) (OE E) = (mφ p (OE E)).B from rfl]
  rw [mul_assoc, mul_left_comm] at e3
  exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff.1 ht).1 (_ - _) (by rw [mul_sub, e3, sub_self]))

end dat

end
end WedgePeriodFrobenius
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin

namespace PeriodModule
namespace FrobeniusIterateProduct₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem iter_eq {R : Type} [CommRing R] (φ : R →+* R) (B q m my : R) (hq : φ q = q)
    (hm : B * φ m = q * m) (hmy : B * φ my = q * (my + m)) (n : ℕ) :
    (∏ k ∈ Finset.range n, φ^[k] B) * φ^[n] m = q ^ n * m ∧
      (∏ k ∈ Finset.range n, φ^[k] B) * φ^[n] my = q ^ n * (my + n * m) := by
  have hqk : ∀ k, φ^[k] q = q := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hq]
  have hit : ∀ (k : ℕ) (a b : R), φ^[k] (a * b) = φ^[k] a * φ^[k] b := fun k a b => by
    rw [← RingHom.coe_pow, map_mul]
  have hadd : ∀ (k : ℕ) (a b : R), φ^[k] (a + b) = φ^[k] a + φ^[k] b := fun k a b => by
    rw [← RingHom.coe_pow, map_add]
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih
    have a1 : φ^[n] B * φ^[n + 1] m = q * φ^[n] m := by
      rw [Function.iterate_succ_apply, ← hit, hm, hit, hqk]
    have a2 : φ^[n] B * φ^[n + 1] my = q * (φ^[n] my + φ^[n] m) := by
      rw [Function.iterate_succ_apply, ← hit, hmy, hit, hqk, hadd]
    rw [Finset.prod_range_succ]
    constructor
    · rw [mul_assoc, a1, mul_left_comm, i1, pow_succ]; ring
    · rw [mul_assoc, a2, mul_left_comm, mul_add, i2, i1, pow_succ]; push_cast; ring

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

omit [FiniteDimensional ℚ_[p] E] in
theorem phi_aB (a : OE E) : BreuilKisin.fB (p := p) _ (BreuilKisin.aB _ a) = BreuilKisin.aB _ a := by
  show (mφ p (OE E)).B (rB p _ (aR p _ a)) = rB p _ (aR p _ a)
  rw [Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl

theorem iter_eps (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (j : ZMod F) (k : ℕ) :
    (BreuilKisin.fB (p := p) _)^[k] (rB p _ (ε j)) = rB p _ (ε (j + k)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, InitialSubsetSupport.phi_eps hG]; push_cast; ring_nf

omit [FiniteDimensional ℚ_[p] E] in
theorem iter_aB (a : OE E) (k : ℕ) : (BreuilKisin.fB (p := p) _)^[k] (BreuilKisin.aB _ a) = BreuilKisin.aB _ a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, phi_aB]

theorem prod_cyc (b : ZMod F → OE E) (j : ZMod F) :
    ∏ k ∈ Finset.range F, b (j - (k : ZMod F)) = ∏ j', b j' := by
  refine Finset.prod_bij (fun k _ => j - (k : ZMod F)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro k₁ h₁ k₂ h₂ h
    have : ((k₁ : ℕ) : ZMod F) = (k₂ : ZMod F) := by linear_combination -h
    rw [ZMod.natCast_eq_natCast_iff'] at this
    rw [Nat.mod_eq_of_lt (Finset.mem_range.1 h₁), Nat.mod_eq_of_lt (Finset.mem_range.1 h₂)] at this
    exact this
  · intro j' _
    refine ⟨(j - j').val, Finset.mem_range.2 (ZMod.val_lt _), ?_⟩
    rw [ZMod.natCast_zmod_val]; ring

theorem prod_B (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (b : ZMod F → OE E) :
    ∏ k ∈ Finset.range F, (BreuilKisin.fB (p := p) _)^[k] (∑ j, rB p _ (ε j) * BreuilKisin.aB _ (b j)) = BreuilKisin.aB _ (∏ j, b j) := by
  obtain ⟨ho, hid, hs⟩ := UnipotentCompoundMatrix.eps_o hG
  have e1 : ∀ k, (BreuilKisin.fB (p := p) _)^[k] (∑ j, rB p _ (ε j) * BreuilKisin.aB _ (b j)) =
      ∑ j, rB p _ (ε j) * BreuilKisin.aB _ (b (j - (k : ZMod F))) := fun k => by
    rw [← RingHom.coe_pow, map_sum]
    simp only [map_mul, RingHom.coe_pow, iter_eps hG, iter_aB]
    exact Fintype.sum_equiv (Equiv.addRight (k : ZMod F)) _ _ fun j => by simp
  rw [Finset.prod_congr rfl fun k _ => e1 k, UnipotentCompoundMatrix.prod_idem _ _ ho hid hs]
  simp only [← map_prod, prod_cyc]
  rw [← Finset.sum_mul, hs, one_mul]

end dat

end
end FrobeniusIterateProduct₂
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin

namespace PeriodModule
namespace MonodromyCommutation
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

omit [FiniteDimensional ℚ_[p] E] in
theorem common (bb : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))) (c : Fin m → Fin m → ℕ)
    (A : Fin m → Fin m → ZMod F → OE E)
    (h : ∀ a b, (p : BmaxPlusWithCoefficients p (OE E)) ^ c a b * bb a b = ∑ j, rB p _ (ε j) * BreuilKisin.aB (p := p) _ (A a b j)) :
    ∃ (c0 : ℕ) (M : ZMod F → Matrix (Fin m) (Fin m) (OE E)), ∀ a b,
      (p : BmaxPlusWithCoefficients p (OE E)) ^ c0 * bb a b = ∑ j, rB p _ (ε j) * BreuilKisin.aB (p := p) _ (M j a b) := by
  refine ⟨∑ ab : Fin m × Fin m, c ab.1 ab.2, fun j a b => (p : OE E) ^ ((∑ ab : Fin m × Fin m, c ab.1 ab.2) - c a b) *
    A a b j, fun a b => ?_⟩
  have hle : c a b ≤ ∑ ab : Fin m × Fin m, c ab.1 ab.2 :=
    Finset.single_le_sum (f := fun ab : Fin m × Fin m => c ab.1 ab.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (a, b))
  rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, h a b, Finset.mul_sum, Nat.sub_add_cancel hle]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, map_natCast]; ring

theorem n_entry (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (a b : Fin m) :
    N a b = ∑ j, rB p _ (ε j) * BreuilKisin.aB (p := p) _ (ν j a b) := by
  rw [hG.mon, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

theorem comm0 (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (B' : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E)))
    (M : ZMod F → Matrix (Fin m) (Fin m) (OE E)) (hB : ∀ a b, B' a b = ∑ j, rB p _ (ε j) * BreuilKisin.aB (p := p) _ (M j a b))
    (hc : N * B' = B' * N) : ν 0 * M 0 = M 0 * ν 0 := by
  refine Matrix.ext fun a b => ?_
  apply PeriodQuotientInjectivity.q_aB_inj hG 0
  have e := congrArg (fun X => Ideal.Quotient.mk (PeriodQuotientInjectivity.IdempotentComplementIdeal ε 0) (X a b)) hc
  simp only [Matrix.mul_apply, map_sum, map_mul, n_entry hG, hB, PeriodQuotientInjectivity.q_sum hG] at e
  simpa [Matrix.mul_apply, map_sum, map_mul] using e

theorem phi_comp (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (B' : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E)))
    (M : ZMod F → Matrix (Fin m) (Fin m) (OE E)) (hB : ∀ a b, B' a b = ∑ j, rB p _ (ε j) * BreuilKisin.aB (p := p) _ (M j a b))
    (hφ : δ.A0.val * B'.map (BreuilKisin.fB (p := p) _) = (p : BmaxPlusWithCoefficients p (OE E)) • (B' * δ.A0.val)) (k : ZMod F) :
    Matrix.diagonal (α k) * M (k - 1) = (p : OE E) • (M k * Matrix.diagonal (α k)) := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
  apply PeriodQuotientInjectivity.q_aB_inj hG k
  have e := congrArg (fun X => Ideal.Quotient.mk (PeriodQuotientInjectivity.IdempotentComplementIdeal ε k) (X a b)) hφ
  simp only [UnipotentCompoundMatrix.a0_diag hG, UnipotentCompoundMatrix.dA, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, map_mul, hB] at e
  have e1 : ∀ a b, BreuilKisin.fB (p := p) _ (∑ j, rB p _ (ε j) * BreuilKisin.aB (p := p) _ (M j a b)) =
      ∑ j, rB p _ (ε j) * BreuilKisin.aB (p := p) _ (M (j - 1) a b) := fun a b => by
    rw [map_sum]
    simp only [map_mul, InitialSubsetSupport.phi_eps hG, FrobeniusIterateProduct₂.phi_aB]
    exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod F)) _ _ fun j => by simp
  rw [e1] at e
  simp only [PeriodQuotientInjectivity.q_sum hG] at e
  simp only [map_mul, map_natCast] at e ⊢
  linear_combination e

end dat

end
end MonodromyCommutation
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin

namespace PeriodModule
namespace AdjointPeriodIterate
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem prod_shift {F : ℕ} [NeZero F] {R : Type} [CommMonoid R] (b : ZMod F → R) :
    ∏ k ∈ Finset.range F, b ((k : ZMod F) + 1) = ∏ j, b j := by
  refine Finset.prod_bij (fun k _ => (k : ZMod F) + 1) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro k₁ h₁ k₂ h₂ h
    have : ((k₁ : ℕ) : ZMod F) = (k₂ : ZMod F) := add_right_cancel h
    rw [ZMod.natCast_eq_natCast_iff'] at this
    rw [Nat.mod_eq_of_lt (Finset.mem_range.1 h₁), Nat.mod_eq_of_lt (Finset.mem_range.1 h₂)] at this
    exact this
  · intro j _
    refine ⟨(j - 1).val, Finset.mem_range.2 (ZMod.val_lt _), ?_⟩
    rw [ZMod.natCast_zmod_val]; ring

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

theorem iter_M (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (M : ZMod F → Matrix (Fin m) (Fin m) (OE E))
    (hrel : ∀ k : ZMod F, Matrix.diagonal (α k) * M (k - 1) = (p : OE E) • (M k * Matrix.diagonal (α k))) (n : ℕ) :
    Matrix.diagonal (fun l => ∏ k ∈ Finset.range n, α ((k : ZMod F) + 1) l) * M 0 =
      (p : OE E) ^ n • (M (n : ZMod F) * Matrix.diagonal (fun l => ∏ k ∈ Finset.range n, α ((k : ZMod F) + 1) l)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : Matrix.diagonal (fun l => ∏ k ∈ Finset.range (n + 1), α ((k : ZMod F) + 1) l) =
        Matrix.diagonal (α ((n : ZMod F) + 1)) * Matrix.diagonal (fun l => ∏ k ∈ Finset.range n, α ((k : ZMod F) + 1) l) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; funext l; rw [Finset.prod_range_succ, mul_comm]
    have hd' : Matrix.diagonal (fun l => ∏ k ∈ Finset.range (n + 1), α ((k : ZMod F) + 1) l) =
        Matrix.diagonal (fun l => ∏ k ∈ Finset.range n, α ((k : ZMod F) + 1) l) * Matrix.diagonal (α ((n : ZMod F) + 1)) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; funext l; rw [Finset.prod_range_succ]
    have hr := hrel ((n : ZMod F) + 1)
    rw [add_sub_cancel_right] at hr
    calc _ = Matrix.diagonal (α ((n : ZMod F) + 1)) *
          (Matrix.diagonal (fun l => ∏ k ∈ Finset.range n, α ((k : ZMod F) + 1) l) * M 0) := by
            rw [hd, Matrix.mul_assoc]
      _ = (p : OE E) ^ n • ((Matrix.diagonal (α ((n : ZMod F) + 1)) * M n) *
          Matrix.diagonal (fun l => ∏ k ∈ Finset.range n, α ((k : ZMod F) + 1) l)) := by
            rw [ih, Matrix.mul_smul, Matrix.mul_assoc]
      _ = _ := by
            rw [hr, Matrix.smul_mul, smul_smul, ← pow_succ, Matrix.mul_assoc, ← hd, Nat.cast_succ]

theorem m_zero (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (M : ZMod F → Matrix (Fin m) (Fin m) (OE E))
    (hrel : ∀ k : ZMod F, Matrix.diagonal (α k) * M (k - 1) = (p : OE E) • (M k * Matrix.diagonal (α k)))
    (h0 : M 0 = 0) : ∀ j, M j = 0 := by
  have hn : ∀ n : ℕ, M (n : ZMod F) = 0 := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have hr := hrel ((n : ZMod F) + 1)
      rw [add_sub_cancel_right, ih, Matrix.mul_zero] at hr
      refine Matrix.ext fun a b => ?_
      have e := congrFun (congrFun hr a) b
      rw [Matrix.zero_apply, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul] at e
      have hp : (p : OE E) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      rw [Nat.cast_succ, Matrix.zero_apply]
      rcases mul_eq_zero.1 e.symm with h | h
      · exact absurd h hp
      · exact (mul_eq_zero.1 h).resolve_right (FrobeniusEigenvalueNonzero.alpha_ne hG _ b)
  intro j
  have := hn j.val
  rwa [ZMod.natCast_zmod_val] at this

theorem g2_M (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (M : ZMod F → Matrix (Fin m) (Fin m) (OE E))
    (hrel : ∀ k : ZMod F, Matrix.diagonal (α k) * M (k - 1) = (p : OE E) • (M k * Matrix.diagonal (α k)))
    (hc : ν 0 * M 0 = M 0 * ν 0) : ∀ j, M j = 0 := by
  refine m_zero hG M hrel ?_
  have hit := iter_M hG M hrel F
  rw [ZMod.natCast_self] at hit
  have hΦ : (fun l => ∏ k ∈ Finset.range F, α ((k : ZMod F) + 1) l) = fun l => ∏ ψ, α ψ l :=
    funext fun l => prod_shift (fun ψ => α ψ l)
  rw [hΦ] at hit
  set f : OE E →+* Qp p := (OE E).val.toRingHom
  have hinj : Function.Injective f := Subtype.val_injective
  set Y0 := (M 0).map f
  have h1 : Y0 * (Matrix.diagonal fun l => ((∏ ψ, α ψ l : OE E) : Qp p)) ^ 1 =
      ((p : Qp p) ^ (F * 1))⁻¹ • ((Matrix.diagonal fun l => ((∏ ψ, α ψ l : OE E) : Qp p)) ^ 1 * Y0) := by
    have e := congrArg (fun X => X.map f) hit
    simp only [Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul f), Matrix.diagonal_map (map_zero f)] at e
    simp only [pow_one, mul_one]
    have hp : ((p : Qp p) ^ F) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    have e2 : f ((p : OE E) ^ F) = (p : Qp p) ^ F := by simp [f]
    rw [e2] at e
    have e' : (Matrix.diagonal fun l => ((∏ ψ, α ψ l : OE E) : Qp p)) * Y0 =
        ((p : Qp p) ^ F) • (Y0 * Matrix.diagonal fun l => ((∏ ψ, α ψ l : OE E) : Qp p)) := e
    rw [e', smul_smul, inv_mul_cancel₀ hp, one_smul]
  have h2 : Y0 * (ν 0).map f = (ν 0).map f * Y0 := by
    simp only [Y0, ← Matrix.map_mul, hc]
  have := hG.g2 1 Y0 one_pos h1 h2
  refine Matrix.ext fun a b => hinj ?_
  have e := congrFun (congrFun this a) b
  simpa [Y0] using e

end dat

end
end AdjointPeriodIterate
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin

namespace PeriodModule
namespace AdjointTwistPeriodVanishing
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i} {H : Subgroup (Γ p)} {ρ₀ : Γ p → GL (Fin m) (OE E)}

theorem frobenius_conjugatedPeriodMatrix (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (g' : ℕ) (x : Fin m × Fin m → BmaxPlusWithCoefficients p (OE E))
    (hxφ : ∀ s, BreuilKisin.fB (p := p) _ (x s) = (p : BmaxPlusWithCoefficients p (OE E)) ^ g' * x s) :
    δ.A0.val * (AdjointTwistedInvariance.yA δ x).map (BreuilKisin.fB (p := p) _) =
      (p : BmaxPlusWithCoefficients p (OE E)) ^ (δ.c + g' + 1) • (AdjointTwistedInvariance.yA δ x * δ.A0.val) := by
  have e1 : (AdjointKroneckerProduct.mat fun s => tB p (OE E) * x s).map (BreuilKisin.fB (p := p) _) =
      (p : BmaxPlusWithCoefficients p (OE E)) ^ (g' + 1) • AdjointKroneckerProduct.mat fun s => tB p (OE E) * x s := by
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.map_apply, AdjointKroneckerProduct.mat, Matrix.smul_apply, smul_eq_mul, map_mul, hxφ]
    rw [show BreuilKisin.fB (p := p) (OE E) (tB p (OE E)) = (p : BmaxPlusWithCoefficients p (OE E)) * tB p (OE E) from PadicHodge.t_phi]
    ring
  have e2 : δ.P.map (BreuilKisin.fB (p := p) _) = δ.P * δ.A0.val := δ.phi
  have e3 := WedgePeriodFrobenius.a0_phiQ δ
  unfold AdjointTwistedInvariance.yA
  rw [Matrix.map_mul, Matrix.map_mul, e1, e2]
  calc δ.A0.val * (δ.Q.map (BreuilKisin.fB (p := p) _) * ((p : BmaxPlusWithCoefficients p (OE E)) ^ (g' + 1) • AdjointKroneckerProduct.mat fun s => tB p (OE E) * x s) *
        (δ.P * δ.A0.val))
      = (δ.A0.val * δ.Q.map (BreuilKisin.fB (p := p) _)) * ((p : BmaxPlusWithCoefficients p (OE E)) ^ (g' + 1) • AdjointKroneckerProduct.mat fun s => tB p (OE E) * x s) *
        δ.P * δ.A0.val := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [e3]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add]
      congr 1; ring

theorem g2_datum (hE : SemistableCompatibility.T.NilpotentExpLaws p) (hI : SemistableCompatibility.T.PeriodInvariants₂ p) (hIE : InvEps p) (hB : Big H E)
    (hH : IsOpen (H : Set (Γ p))) (hR : RDx H F) (hεH : ∀ h ∈ H, ∀ j, (mσ _ h).R (ε j) = ε j)
    (hG : SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs) (hN : SemistableCompatibility.GalN δ N H ρ₀) (g' : ℕ) :
    ¬ HasPer H (cyclotomicTwist₂ 1 (adR ρ₀)) (AlgHom.id ℤ_[p] (OE E)) g' 0 := by
  rintro ⟨x, ⟨hxφ, hxI, -⟩, hx0⟩
  obtain ⟨hc, hinv, hbb⟩ := AdjointTwistedInvariance.adj_y hE hI hN g' x hxI
  set k := δ.c + g'
  set Y := AdjointTwistedInvariance.yA δ x with hY
  choose bb hbb using hbb
  have ht := WedgePeriodExistence.t_pow_mem_nonZeroDivisors₃ E k
  have hbbI : ∀ h ∈ H, ∀ a b, BreuilKisin.gB _ h (bb a b) = bb a b := by
    intro h hh a b
    have hz : IsUnit (W.zB p (OE E) (chi h) ^ k) :=
      ((Units.isUnit (cyclotomicCharacter (Qp p) p h.toRingEquiv)).map (W.zB p (OE E))).pow k
    have e := hinv h hh a b
    rw [hbb, map_mul, map_pow, show BreuilKisin.gB (p := p) (OE E) h (tB p (OE E)) = W.zB p (OE E) (chi h) * tB p (OE E) from
      W.σ_t h, mul_pow] at e
    have e2 : W.zB p (OE E) (chi h) ^ k * (tB p (OE E) ^ k * (BreuilKisin.gB _ h (bb a b) - bb a b)) = 0 := by
      linear_combination e
    exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff.1 ht).1 _ (hz.mul_right_eq_zero.1 e2))
  have hIE' := fun a b => hIE E H F ε hB hH hR hG.eps hεH (bb a b) (fun h hh => hbbI h hh a b)
  choose c A hA using hIE'
  obtain ⟨c0, M, hM⟩ := MonodromyCommutation.common (Matrix.of bb) c A hA
  set B' : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E)) := (p : BmaxPlusWithCoefficients p (OE E)) ^ c0 • Matrix.of bb with hB'
  have hBe : ∀ a b, B' a b = ∑ j, rB p _ (ε j) * BreuilKisin.aB (p := p) _ (M j a b) := fun a b => hM a b
  have hYb : Y = tB p (OE E) ^ k • Matrix.of bb := Matrix.ext fun a b => hbb a b
  have hpu : IsUnit ((p : BmaxPlusWithCoefficients p (OE E)) ^ k) := PadicHodge.isUnit_p_bmaxPlusWithCoefficients.pow k
  have hcomm : N * B' = B' * N := by
    have e : tB p (OE E) ^ k • (N * Matrix.of bb - Matrix.of bb * N) = 0 := by
      rw [smul_sub, ← Matrix.mul_smul, ← Matrix.smul_mul, ← hYb, hc, sub_self]
    have e2 : N * Matrix.of bb = Matrix.of bb * N := by
      refine sub_eq_zero.1 (Matrix.ext fun a b => ?_)
      have := congrFun (congrFun e a) b
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
      exact (mem_nonZeroDivisors_iff.1 ht).1 _ this
    rw [hB', Matrix.mul_smul, e2, Matrix.smul_mul]
  have hφ : δ.A0.val * B'.map (BreuilKisin.fB (p := p) _) = (p : BmaxPlusWithCoefficients p (OE E)) • (B' * δ.A0.val) := by
    have e := frobenius_conjugatedPeriodMatrix hG g' x hxφ
    rw [← hY, hYb] at e
    have e3 : (tB p (OE E) ^ k • Matrix.of bb).map (BreuilKisin.fB (p := p) _) =
        ((p : BmaxPlusWithCoefficients p (OE E)) ^ k * tB p (OE E) ^ k) • (Matrix.of bb).map (BreuilKisin.fB (p := p) _) := by
      refine Matrix.ext fun a b => ?_
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow]
      rw [show BreuilKisin.fB (p := p) (OE E) (tB p (OE E)) = (p : BmaxPlusWithCoefficients p (OE E)) * tB p (OE E) from PadicHodge.t_phi, mul_pow]
    rw [e3, Matrix.mul_smul, Matrix.smul_mul, smul_smul] at e
    have e4 : δ.A0.val * (Matrix.of bb).map (BreuilKisin.fB (p := p) _) = (p : BmaxPlusWithCoefficients p (OE E)) • (Matrix.of bb * δ.A0.val) := by
      refine Matrix.ext fun a b => ?_
      have f := congrFun (congrFun e a) b
      simp only [Matrix.smul_apply, smul_eq_mul] at f
      rw [Matrix.smul_apply, smul_eq_mul]
      have f2 : tB p (OE E) ^ k * ((p : BmaxPlusWithCoefficients p (OE E)) ^ k *
          ((δ.A0.val * (Matrix.of bb).map (BreuilKisin.fB (p := p) _)) a b - (p : BmaxPlusWithCoefficients p (OE E)) * (Matrix.of bb * δ.A0.val) a b)) = 0 := by
        rw [pow_succ] at f; linear_combination f
      exact sub_eq_zero.1 (hpu.mul_right_eq_zero.1 ((mem_nonZeroDivisors_iff.1 ht).1 _ f2))
    have e5 : B'.map (BreuilKisin.fB (p := p) _) = (p : BmaxPlusWithCoefficients p (OE E)) ^ c0 • (Matrix.of bb).map (BreuilKisin.fB (p := p) _) := by
      refine Matrix.ext fun a b => ?_
      simp [hB', map_mul, map_pow, map_natCast]
    rw [e5, Matrix.mul_smul, e4, hB', Matrix.smul_mul, smul_smul, smul_smul, mul_comm]
  have hrel := fun k => MonodromyCommutation.phi_comp hG B' M hBe hφ k
  have hc0 := MonodromyCommutation.comm0 hG B' M hBe hcomm
  have hMz := AdjointPeriodIterate.g2_M hG M hrel hc0
  have hbb0 : ∀ a b, bb a b = 0 := by
    intro a b
    have e := hBe a b
    simp only [hMz, Matrix.zero_apply, map_zero, mul_zero, Finset.sum_const_zero] at e
    rw [hB', Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at e
    exact (PadicHodge.isUnit_p_bmaxPlusWithCoefficients.pow c0).mul_right_eq_zero.1 e
  have hY0 : Y = 0 := by rw [hYb]; exact Matrix.ext fun a b => by simp [hbb0]
  apply hx0
  have ht2 := WedgePeriodExistence.t_pow_mem_nonZeroDivisors₃ E (δ.c + δ.c + 1)
  have hqp := FrobeniusEigenvalueNonzero.mul_comm_eq_smul_one_of_nonZeroDivisor _ _ _ (WedgePeriodExistence.t_pow_mem_nonZeroDivisors₃ E δ.c) δ.PQ
  have e : δ.P * Y * δ.Q = (tB p (OE E) ^ (δ.c + δ.c + 1)) • AdjointKroneckerProduct.mat x := by
    rw [hY]; unfold AdjointTwistedInvariance.yA
    rw [show δ.P * (δ.Q * AdjointKroneckerProduct.mat (fun s => tB p (OE E) * x s) * δ.P) * δ.Q =
      (δ.P * δ.Q) * AdjointKroneckerProduct.mat (fun s => tB p (OE E) * x s) * (δ.P * δ.Q) by simp only [Matrix.mul_assoc]]
    rw [δ.PQ, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.smul_apply, AdjointKroneckerProduct.mat, smul_eq_mul]; ring
  rw [hY0, Matrix.mul_zero, Matrix.zero_mul] at e
  funext s
  have f := congrFun (congrFun e s.1) s.2
  rw [Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul] at f
  exact (mem_nonZeroDivisors_iff.1 ht2).1 _ f.symm

end dat

end
end AdjointTwistPeriodVanishing
end PeriodModule
end

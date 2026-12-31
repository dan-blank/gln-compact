import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.LocalNorms
import Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Deformations
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.TeichmullerLift
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.PotentiallyCrystallineLift
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
section
open Matrix
open TotallyRealModularity.Kb
noncomputable section
namespace TotallyRealModularity.H.x
variable {k : Type} [Field k] {l p : ℕ} [Fact l.Prime] [CharP k l]

lemma p_ne (c : l.Coprime p) : (p : k) ≠ 0 := fun e =>
  (Fact.out : l.Prime).coprime_iff_not_dvd.1 c ((CharP.cast_eq_zero_iff k l p).1 e)
lemma n_ne (hl : 5 ≤ l) {n : ℕ} (a : 0 < n) (b : n < 5) : (n : k) ≠ 0 := fun e =>
  absurd (Nat.le_of_dvd a ((CharP.cast_eq_zero_iff k l n).1 e)) (by omega)

lemma upperTriangular_pow (a : kˣ) (y : k) (n : ℕ) : Up a a (a * y) ^ n = Up (a ^ n) (a ^ n) (n * (a ^ n : kˣ) * y) := by
  induction n with
  | zero => simp [Up_one]
  | succ n ih =>
    rw [pow_succ, ih, Up_mul, pow_succ a n]; congr 1
    push_cast; ring

def IsScalarMatrixGLTwo (q : GL (Fin 2) k) : Prop := q.val 0 1 = 0 ∧ q.val 1 0 = 0 ∧ q.val 0 0 = q.val 1 1

lemma IsScalarMatrixGLTwo.comm {q : GL (Fin 2) k} (h : IsScalarMatrixGLTwo q) (x : GL (Fin 2) k) : q * x = x * q := by
  obtain ⟨a, b, c⟩ := h
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, mul_comm]
lemma IsScalarMatrixGLTwo.cj {t : GL (Fin 2) k} (h : IsScalarMatrixGLTwo t) (c : GL (Fin 2) k) : c * t * c⁻¹ = t := by
  rw [← h.comm c]; simp

lemma det_val_ne_zero₃ (g : GL (Fin 2) k) : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

lemma comm_conj (t2 : (2 : k) ≠ 0) {q : GL (Fin 2) k} {c : k} (c0 : c ≠ 0)
    (h : q * (Up 1 1 c * q * (Up 1 1 c)⁻¹) = (Up 1 1 c * q * (Up 1 1 c)⁻¹) * q) :
    q.val 1 0 = 0 ∧ q.val 0 0 = q.val 1 1 := by
  set r := Up 1 1 c * q * (Up 1 1 c)⁻¹ with hr
  have e : r * Up 1 1 c = Up 1 1 c * q := by simp [hr]
  have E := fun i j => congrArg (fun u : GL (Fin 2) k => u.val i j) e
  have H := fun i j => congrArg (fun u : GL (Fin 2) k => u.val i j) h
  have e00 := E 0 0
  have e01 := E 0 1
  have e10 := E 1 0
  have e11 := E 1 1
  have h10 := H 1 0
  have h01 := H 0 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11 h10 h01
  have a : r.val 0 0 = q.val 0 0 + c * q.val 1 0 := e00
  have d : r.val 1 1 = q.val 1 1 - c * q.val 1 0 := by rw [e10] at e11; linear_combination e11
  have y : q.val 1 0 = 0 := by
    have : 2 * c * q.val 1 0 ^ 2 = 0 := by
      rw [e10, a, d] at h10
      linear_combination h10
    simpa [t2, c0] using this
  refine ⟨y, ?_⟩
  have b : r.val 0 1 = q.val 0 1 + c * q.val 1 1 - q.val 0 0 * c := by rw [a, y] at e01; linear_combination e01
  have : c * (q.val 0 0 - q.val 1 1) ^ 2 = 0 := by
    rw [a, b, d, y] at h01
    linear_combination -h01
  have := (mul_eq_zero.1 this).resolve_left c0
  exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero this)

lemma tri_sc {j : ℕ} (c : l.Coprime p) {q : GL (Fin 2) k} (h : q ^ p ^ j = 1) (a : q.val 1 0 = 0)
    (b : q.val 0 0 = q.val 1 1) : IsScalarMatrixGLTwo q := by
  have d := det_val_ne_zero₃ q
  rw [Matrix.det_fin_two, a, mul_zero, sub_zero, b] at d
  have n : q.val 1 1 ≠ 0 := left_ne_zero_of_mul d
  have e : q = Up (Units.mk0 _ n) (Units.mk0 _ n) (Units.mk0 _ n * ((q.val 1 1)⁻¹ * q.val 0 1)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, n]
  rw [e, upperTriangular_pow] at h
  have := congrArg (fun u => u.val 0 1) h
  simp [p_ne (k := k) c, n] at this
  exact ⟨by first | exact this | exact this.symm, a, b⟩

lemma comm2 {x m : Matrix (Fin 2) (Fin 2) k} (h : x * m = m * x) (hx : ¬ (x 0 1 = 0 ∧ x 1 0 = 0 ∧ x 0 0 = x 1 1)) :
    ∃ α β : k, m = α • 1 + β • x := by
  have H := fun i j => congrFun (congrFun h i) j
  have h00 := H 0 0
  have h01 := H 0 1
  have h10 := H 1 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10
  have fin : ∀ α β : k, m 0 0 = α + β * x 0 0 → m 0 1 = β * x 0 1 → m 1 0 = β * x 1 0 → m 1 1 = α + β * x 1 1 →
      m = α • 1 + β • x := fun α β a b c d => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d]
  by_cases a : x 0 1 = 0
  · by_cases b : x 1 0 = 0
    · have c : x 0 0 - x 1 1 ≠ 0 := fun e => hx ⟨a, b, sub_eq_zero.1 e⟩
      obtain ⟨β, e⟩ : ∃ β, m 0 0 - m 1 1 = β * (x 0 0 - x 1 1) := ⟨(m 0 0 - m 1 1) / (x 0 0 - x 1 1), by field_simp⟩
      refine ⟨_, β, fin (m 0 0 - β * x 0 0) β (by ring) ?_ ?_ (by linear_combination -e)⟩
      · rw [a, mul_zero]
        exact (mul_eq_zero.1 (show (x 0 0 - x 1 1) * m 0 1 = 0 by linear_combination h01 - (m 1 1 - m 0 0) * a)).resolve_left c
      · rw [b, mul_zero]
        exact (mul_eq_zero.1 (show (x 0 0 - x 1 1) * m 1 0 = 0 by linear_combination -h10 + (m 0 0 - m 1 1) * b)).resolve_left c
    · obtain ⟨β, e⟩ : ∃ β, m 1 0 = β * x 1 0 := ⟨m 1 0 / x 1 0, by field_simp⟩
      refine ⟨_, β, fin (m 0 0 - β * x 0 0) β (by ring) ?_ e (mul_left_cancel₀ b ?_)⟩
      · rw [a, mul_zero]
        exact (mul_eq_zero.1 (show x 1 0 * m 0 1 = 0 by linear_combination -h00 + m 1 0 * a)).resolve_left b
      · linear_combination -h10 - (x 0 0 - x 1 1) * e
  · obtain ⟨β, e⟩ : ∃ β, m 0 1 = β * x 0 1 := ⟨m 0 1 / x 0 1, by field_simp⟩
    refine ⟨_, β, fin (m 0 0 - β * x 0 0) β (by ring) e (mul_left_cancel₀ a ?_) (mul_left_cancel₀ a ?_)⟩
    · linear_combination h00 + x 1 0 * e
    · linear_combination h01 - (x 0 0 - x 1 1) * e

lemma no_four (t2 : (2 : k) ≠ 0) {A B C D : Matrix (Fin 2) (Fin 2) k} (hAB : A * B = -(B * A)) (hAC : A * C = -(C * A))
    (hAD : A * D = -(D * A)) (hBC : B * C = -(C * B)) (hBD : B * D = -(D * B)) (hCD : C * D = -(D * C))
    (dA : A.det ≠ 0) (dB : B.det ≠ 0) (dC : C.det ≠ 0) (dD : D.det ≠ 0) : False := by
  have m1 : A * (C * D) = (C * D) * A := by
    rw [← mul_assoc, hAC, neg_mul, mul_assoc, hAD, mul_neg, neg_neg, mul_assoc]
  have m2 : B * (C * D) = (C * D) * B := by
    rw [← mul_assoc, hBC, neg_mul, mul_assoc, hBD, mul_neg, neg_neg, mul_assoc]
  have nsc : ¬ (A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 0 0 = A 1 1) := by
    rintro ⟨a, b, c⟩
    have e : A = A 1 1 • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c]
    have : (2 * A 1 1) • B = 0 := by
      rw [e] at hAB
      simp at hAB
      rw [mul_smul, two_smul]
      simpa using eq_neg_iff_add_eq_zero.1 hAB
    have z : A 1 1 ≠ 0 := fun z => dA (by rw [e, z]; simp)
    have := congrArg Matrix.det this
    simp [Matrix.det_smul, t2, z, dB] at this
  obtain ⟨α, β, e⟩ := comm2 m1 nsc
  have b0 : β = 0 := by
    rw [e] at m2
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul] at m2
    have e0 : β • (B * A) = β • (A * B) := add_left_cancel m2
    rw [hAB, smul_neg] at e0
    have e1 : (2 * β) • (B * A) = 0 := by
      rw [mul_smul, two_smul]
      nth_rw 1 [e0]
      simp
    have := congrArg Matrix.det e1
    simp [Matrix.det_smul, Matrix.det_mul, t2, dA, dB] at this
    exact this
  rw [b0, zero_smul, add_zero] at e
  have a0 : α = 0 := by
    have e2 : C * (D * C) = α • C := by rw [← mul_assoc, e]; simp
    have e3 : (2 * α) • C = 0 := by
      rw [mul_smul, two_smul]
      have e4 : D * C = -(α • 1) := by rw [← e, hCD, neg_neg]
      rw [e4] at e2
      simp only [mul_neg, Matrix.mul_smul, mul_one] at e2
      nth_rw 1 [← e2]
      simp
    by_contra z
    have := congrArg Matrix.det e3
    simp [Matrix.det_smul, t2, z, dC] at this
  rw [a0, zero_smul] at e
  have := congrArg Matrix.det e
  simp [Matrix.det_mul, dC, dD] at this
end TotallyRealModularity.H.x
end
end
section
open Matrix
open TotallyRealModularity.Kb
noncomputable section
namespace TotallyRealModularity.H.x
variable {k : Type} [Field k] {l p : ℕ} [Fact l.Prime] [CharP k l]

lemma two_ne (hl : 5 ≤ l) : (2 : k) ≠ 0 := by exact_mod_cast n_ne (k := k) hl (n := 2) (by omega) (by omega)

omit [Fact l.Prime] [CharP k l] in
lemma scalar_eq_one_or_neg_one_of_det_eq_one {t : GL (Fin 2) k} (h : IsScalarMatrixGLTwo t) (d : t.val.det = 1) : t = 1 ∨ t.val = -1 := by
  obtain ⟨a, b, c⟩ := h
  rw [Matrix.det_fin_two, a, b, c] at d
  have : (t.val 1 1 - 1) * (t.val 1 1 + 1) = 0 := by linear_combination d
  rcases mul_eq_zero.1 this with e | e
  · left
    have e : t.val 1 1 = 1 := sub_eq_zero.1 e
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, e]
  · right
    have e : t.val 1 1 = -1 := by linear_combination e
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, e]

omit [Fact l.Prime] [CharP k l] in
lemma det_cm (a b : GL (Fin 2) k) : (a * b * a⁻¹ * b⁻¹).val.det = 1 := by
  have : Matrix.GeneralLinearGroup.det (a * b * a⁻¹ * b⁻¹) = 1 := by
    rw [← commutatorElement_def, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  exact congrArg Units.val this

omit [Fact l.Prime] [CharP k l] in
lemma anticommute_conj (c q X : GL (Fin 2) k) (h : q.val * X.val = -(X.val * q.val)) :
    (c * q * c⁻¹).val * (c * X * c⁻¹).val = -((c * X * c⁻¹).val * (c * q * c⁻¹).val) := by
  have e1 : (c * q * c⁻¹) * (c * X * c⁻¹) = c * (q * X) * c⁻¹ := by group
  have e2 : (c * X * c⁻¹) * (c * q * c⁻¹) = c * (X * q) * c⁻¹ := by group
  rw [← Units.val_mul, ← Units.val_mul, e1, e2]
  simp only [Units.val_mul]
  rw [h]
  simp [mul_neg, neg_mul]

theorem scal (hl : 5 ≤ l) (hp : p.Prime) (c : l.Coprime p) (Q : Subgroup (GL (Fin 2) k)) [Finite Q]
    (pg : ∀ q ∈ Q, ∃ j, q ^ p ^ j = 1) {b : k} (b0 : b ≠ 0)
    (nr : ∀ q ∈ Q, Up 1 1 b * q * (Up 1 1 b)⁻¹ ∈ Q) : ∀ q ∈ Q, IsScalarMatrixGLTwo q := by
  have t2 := two_ne (k := k) hl
  have nrp : ∀ (i : ℕ), ∀ q ∈ Q, Up 1 1 b ^ i * q * (Up 1 1 b ^ i)⁻¹ ∈ Q := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      intro q hq
      have := nr _ (ih q hq)
      rwa [show Up 1 1 b * (Up 1 1 b ^ i * q * (Up 1 1 b ^ i)⁻¹) * (Up 1 1 b)⁻¹ =
        Up 1 1 b ^ (i + 1) * q * (Up 1 1 b ^ (i + 1))⁻¹ by rw [pow_succ']; group] at this
  have A : ∀ d : ℕ, (d : k) ≠ 0 → ∀ q ∈ Q, q * (Up 1 1 b ^ d * q * (Up 1 1 b ^ d)⁻¹) =
      (Up 1 1 b ^ d * q * (Up 1 1 b ^ d)⁻¹) * q → IsScalarMatrixGLTwo q := fun d d0 q hq h => by
    rw [U_pow] at h
    obtain ⟨a, e⟩ := comm_conj t2 (mul_ne_zero d0 b0) h
    obtain ⟨j, hj⟩ := pg q hq
    exact tri_sc c hj a e
  have Z : ∀ q ∈ Q, (∀ y ∈ Q, q * y = y * q) → IsScalarMatrixGLTwo q := fun q hq h =>
    A 1 (by simp) q hq (h _ (nrp 1 q hq))
  by_contra hn
  push Not at hn
  obtain ⟨q₀, hq₀, n₀⟩ := hn
  have : Fact p.Prime := ⟨hp⟩
  have pgQ : IsPGroup p Q := fun q => (pg q q.2).imp fun j h => Subtype.ext (by simpa using h)
  have cen : ∀ q : Q, q ∈ Subgroup.center Q → IsScalarMatrixGLTwo q.1 := fun q h => Z _ q.2 fun y hy =>
    congrArg Subtype.val ((Subgroup.mem_center_iff.1 h ⟨y, hy⟩).symm)
  have ntr : Nontrivial (Q ⧸ Subgroup.center Q) := by
    exact ⟨(⟨q₀, hq₀⟩ : Q), 1, fun e => n₀ (cen ⟨q₀, hq₀⟩ ((QuotientGroup.eq_one_iff _).1 e))⟩
  have := (pgQ.to_quotient (Subgroup.center Q)).center_nontrivial
  obtain ⟨⟨x, hx⟩, x1⟩ := exists_ne (1 : Subgroup.center (Q ⧸ Subgroup.center Q))
  obtain ⟨q', rfl⟩ := QuotientGroup.mk_surjective x
  have Pq : ∀ y ∈ Q, IsScalarMatrixGLTwo (q'.1 * y * q'.1⁻¹ * y⁻¹) := fun y hy => by
    have e' : ((⟨y, hy⟩ : Q) : Q ⧸ Subgroup.center Q) * (q' : Q ⧸ Subgroup.center Q) = (q' : Q ⧸ Subgroup.center Q) * (⟨y, hy⟩ : Q) :=
      Subgroup.mem_center_iff.1 hx _
    have := (QuotientGroup.eq_one_iff (N := Subgroup.center Q) (q' * ⟨y, hy⟩ * q'⁻¹ * (⟨y, hy⟩ : Q)⁻¹)).1 (by
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [← e']; group)
    exact cen _ this
  have nq : ¬ IsScalarMatrixGLTwo q'.1 := fun s => x1 (Subtype.ext ((QuotientGroup.eq_one_iff _).2 (Subgroup.mem_center_iff.2 fun y =>
    Subtype.ext (s.comm y.1).symm)))
  have D : ∀ d : ℕ, (d : k) ≠ 0 → ∀ X : GL (Fin 2) k, X = Up 1 1 b ^ d * q'.1 * (Up 1 1 b ^ d)⁻¹ →
      q'.1.val * X.val = -(X.val * q'.1.val) := fun d d0 X hX => by
    have mX : X ∈ Q := hX ▸ nrp d _ q'.2
    have e : q'.1 * X = (q'.1 * X * q'.1⁻¹ * X⁻¹) * (X * q'.1) := by group
    rcases scalar_eq_one_or_neg_one_of_det_eq_one (Pq X mX) (det_cm _ _) with t | t
    · rw [t, one_mul] at e
      exact absurd (A d d0 _ q'.2 (hX ▸ e)) nq
    · rw [← Units.val_mul, e, Units.val_mul, t, ← Units.val_mul]
      simp
  have W : ∀ i d : ℕ, (d : k) ≠ 0 → (Up 1 1 b ^ i * q'.1 * (Up 1 1 b ^ i)⁻¹).val * (Up 1 1 b ^ (i + d) * q'.1 * (Up 1 1 b ^ (i + d))⁻¹).val =
      -((Up 1 1 b ^ (i + d) * q'.1 * (Up 1 1 b ^ (i + d))⁻¹).val * (Up 1 1 b ^ i * q'.1 * (Up 1 1 b ^ i)⁻¹).val) := fun i d d0 => by
    have e : Up 1 1 b ^ (i + d) * q'.1 * (Up 1 1 b ^ (i + d))⁻¹ =
        Up 1 1 b ^ i * (Up 1 1 b ^ d * q'.1 * (Up 1 1 b ^ d)⁻¹) * (Up 1 1 b ^ i)⁻¹ := by rw [pow_add]; group
    rw [e]
    exact anticommute_conj _ _ _ (D d d0 _ rfl)
  have n1 : ((1 : ℕ) : k) ≠ 0 := n_ne hl (by omega) (by omega)
  have n2 : ((2 : ℕ) : k) ≠ 0 := n_ne hl (by omega) (by omega)
  have n3 : ((3 : ℕ) : k) ≠ 0 := n_ne hl (by omega) (by omega)
  exact no_four t2 (W 0 1 n1) (W 0 2 n2) (W 0 3 n3) (W 1 1 n1) (W 1 2 n2) (W 2 1 n1) (det_val_ne_zero₃ _) (det_val_ne_zero₃ _) (det_val_ne_zero₃ _) (det_val_ne_zero₃ _)

end TotallyRealModularity.H.x
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.B TameTaylorWilesSystems.TameRingComponents IsLocalRing TotallyRealModularity.Kb
open EllipticTateModule (IsOpenKernelHom)
open TotallyRealModularity.G (ek)
open TotallyRealModularity.H.r (zk natCast_val_eq_zmodEmbedding)
noncomputable section
namespace TotallyRealModularity.H.x
variable {l : ℕ} [Fact l.Prime] {F : Fld} {P : Ideal Zb}

variable {s : Rep 2 (kl l)}

def StK (F : Fld) (P : Ideal Zb) (s : Rep 2 (kl l)) : Prop := ∃ X : GL (Fin 2) (kl l),
  (∀ g ∈ loc F P, (X * s g * X⁻¹).val 1 0 = 0 ∧ ek l g * (X * s g * X⁻¹).val 1 1 = (X * s g * X⁻¹).val 0 0) ∧
  ∃ g ∈ Ine P ⊓ Gal F, (X * s g * X⁻¹).val 0 0 = 1 ∧ (X * s g * X⁻¹).val 0 1 ≠ 0

end TotallyRealModularity.H.x
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B TameTaylorWilesSystems.TameRingComponents IsLocalRing Matrix.GeneralLinearGroup TotallyRealModularity.Kb
open EllipticTateModule (IsOpenKernelHom)
open TotallyRealModularity.G (ek)
open TotallyRealModularity.H.r (zk natCast_val_eq_zmodEmbedding)
noncomputable section
namespace TotallyRealModularity.H.x
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {P : Ideal Zb} {s : Rep 2 (kl l)} {φ τ : G}

lemma ek_eq_one_of_Away_of_mem_Ine (K : TameTaylorWilesSystems.Away l F P) {g : G} (h : g ∈ Ine P ⊓ Gal F) : ek l g = 1 := by
  rw [ek, natCast_val_eq_zmodEmbedding, eb_eq_one_of_Away_of_mem_Ine K h, map_one]

end TotallyRealModularity.H.x
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B TameTaylorWilesSystems.TameRingComponents IsLocalRing Matrix.GeneralLinearGroup TotallyRealModularity.Kb
open EllipticTateModule (IsOpenKernelHom)
open TotallyRealModularity.NebentypusAwayFromL (sc sc_comm sc_map)
open TotallyRealModularity.G (ek)
open TotallyRealModularity.H.v (eq_one_of_pow_eq_one_of_residue_eq_one)
noncomputable section
namespace TotallyRealModularity.H.x
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def sA (A : CompleteNoetherianLocalAlgebra E) : (OE E)ˣ →* GL (Fin 2) A.R := sc.comp (Units.map (algebraMap (OE E) A.R).toMonoidHom)
def tw (A : CompleteNoetherianLocalAlgebra E) (c : G → (OE E)ˣ) (r : Rep 2 A.R) : Rep 2 A.R := fun g => sA A (c g) * r g

variable {w : G → (Ol l)ˣ} {F : Fld} {P : Ideal Zb} {ρb : Rep 2 (kl l)}

end TotallyRealModularity.H.x
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.B TameTaylorWilesSystems.TameRingComponents IsLocalRing Matrix.GeneralLinearGroup TotallyRealModularity.Kb
open EllipticTateModule (IsOpenKernelHom)
open EllipticTateModule.BigImagePersistence (zmodCastToCharField)
noncomputable section
namespace TotallyRealModularity.H.qf
variable {l : ℕ} [Fact l.Prime] {F : Fld} {P : Ideal Zb} {φ τ : G} {s : Rep 2 (kl l)}

lemma up_form {x : GL (Fin 2) (kl l)} (a : x.val 1 0 = 0) (b : x.val 0 0 = 1) (c : x.val 1 1 = 1) :
    x = Up 1 1 (x.val 0 1) := Units.ext (by
  ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c])

lemma lineI (hτ : TameTaylorWilesSystems.GeneratesProLInertia l F P τ) (hs : IsOpenKernelHom (loc F P) s)
    (h0 : ∀ g ∈ Ine P ⊓ Gal F, (s g).val 1 0 = 0 ∧ (s g).val 0 0 = 1 ∧ (s g).val 1 1 = 1) :
    ∀ g ∈ Ine P ⊓ Gal F, ∃ n : ℕ, (s g).val 0 1 = n * (s τ).val 0 1 := by
  intro g hg
  have form : ∀ g ∈ Ine P ⊓ Gal F, s g = Up 1 1 ((s g).val 0 1) := fun g hg =>
    up_form (h0 g hg).1 (h0 g hg).2.1 (h0 g hg).2.2
  have pl : ∀ g ∈ Ine P ⊓ Gal F, s g ^ l = 1 := fun g hg => by
    rw [form g hg, U_pow]
    simp [Up_one]
  have hI : IsHom (Ine P ⊓ Gal F) s := fun x hx y hy => hs.1 x (ile hx) y (ile hy)
  obtain ⟨N, fN, hN⟩ := hs.2
  have m := hτ.2 _ s hI ⟨N, fN, fun g hg h => hN g ⟨ile hg, h⟩⟩
    (fun g hg => ⟨1, by simpa using pl g hg⟩) g hg
  have fo : IsOfFinOrder (s τ) := isOfFinOrder_iff_pow_eq_one.2 ⟨l, (Fact.out : l.Prime).pos, pl τ hτ.1⟩
  obtain ⟨n, hn⟩ := fo.mem_powers_iff_mem_zpowers.2 m
  refine ⟨n, ?_⟩
  have e : s g = Up 1 1 ((n : kl l) * (s τ).val 0 1) := by
    rw [← U_pow, ← form τ hτ.1]; exact hn.symm
  rw [e]; simp

lemma mul_entries_upperTriangular {x y : GL (Fin 2) (kl l)} (_ : y.val 1 0 = 0) (b : x.val 0 0 = 1) (c : x.val 1 0 = 0) :
    (x * y).val 0 1 = y.val 0 1 + x.val 0 1 * y.val 1 1 ∧ (x * y).val 1 1 = x.val 1 1 * y.val 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, b, c]

lemma line (K : TameTaylorWilesSystems.Away l F P) (hφ : IsFrob F P φ) (hτ : TameTaylorWilesSystems.GeneratesProLInertia l F P τ) (hs : IsOpenKernelHom (loc F P) s)
    (h0 : ∀ g ∈ loc F P, (s g).val 1 0 = 0 ∧ (s g).val 0 0 = 1)
    (hd : ∀ g ∈ loc F P, (s g).val 1 1 = 1 ∨ (s g).val 1 1 = -1)
    (hi : ∀ g ∈ Ine P ⊓ Gal F, (s g).val 1 1 = 1) (hf : (s φ).val 0 1 = 0) :
    ∀ g ∈ loc F P, ∃ b : ZMod l, (s g).val 0 1 = zmodCastToCharField l b * (s τ).val 0 1 := by
  intro g hg
  obtain ⟨N, fN, hN⟩ := hs.2
  have hφm := LocalLiftingRing.frob_loc K.1 K.2.1 hφ
  obtain ⟨a, σ, u, h1, h2, h3, rfl⟩ := exists_eq_inertia_mul_pow_mul K.1 K.2.1 hφ N fN g hg
  have e1 : s u = 1 := hN u ⟨h2, h3⟩
  have pw : ∀ a : ℕ, (s (φ ^ a)).val 0 1 = 0 := fun a => by
    induction a with
    | zero =>
      have : s (φ ^ 0) = 1 := by rw [pow_zero]; exact AutomorphyLiftingStatement.IsHom.one hs.1
      rw [this]; simp
    | succ a ih =>
      rw [pow_succ, hs.1 _ (pow_mem hφm a) _ hφm, (mul_entries_upperTriangular (h0 φ hφm).1 (h0 _ (pow_mem hφm a)).2 (h0 _ (pow_mem hφm a)).1).1, ih, hf]
      simp
  have mφ := pow_mem hφm a
  obtain ⟨n, hn⟩ := lineI hτ hs (fun g hg => ⟨(h0 g (ile hg)).1, (h0 g (ile hg)).2, hi g hg⟩) σ h1
  rw [hs.1 _ (mul_mem (ile h1) mφ) _ h2, e1, mul_one, hs.1 _ (ile h1) _ mφ,
    (mul_entries_upperTriangular (h0 _ mφ).1 (h0 _ (ile h1)).2 (h0 _ (ile h1)).1).1, pw, hn, zero_add]
  rcases hd _ mφ with e | e
  · exact ⟨n, by rw [e, map_natCast, mul_one]⟩
  · exact ⟨-n, by rw [e, map_neg, map_natCast]; ring⟩

end TotallyRealModularity.H.qf
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.B TameTaylorWilesSystems.TameRingComponents IsLocalRing Matrix.GeneralLinearGroup TotallyRealModularity.Kb
open EllipticTateModule (IsOpenKernelHom)
open EllipticTateModule.BigImagePersistence (zmodCastToCharField)
open TotallyRealModularity.H.v (CosetRepresentative₃ OneOrElement PowZModVal Ps_mul res_Ps rep_of)
noncomputable section
namespace TotallyRealModularity.H.qf
section gen
variable {k : Type} [Field k]

lemma tw_e {x : GL (Fin 2) k} (a : x.val 1 0 = 0) (b : x.val 0 0 = 1) (y : k) :
    (x * Up 1 1 (-y)).val 1 0 = 0 ∧ (x * Up 1 1 (-y)).val 0 0 = 1 ∧ (x * Up 1 1 (-y)).val 0 1 = x.val 0 1 - y ∧
      (x * Up 1 1 (-y)).val 1 1 = x.val 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, a, b]
  ring

end gen

variable {l : ℕ} [Fact l.Prime] {F : Fld} {P : Ideal Zb} {φ τ : G} {s : Rep 2 (kl l)}

section
variable (K : TameTaylorWilesSystems.Away l F P) (hφ : IsFrob F P φ) (hτ : TameTaylorWilesSystems.GeneratesProLInertia l F P τ) (hs : IsOpenKernelHom (loc F P) s)
  (h0 : ∀ g ∈ loc F P, (s g).val 1 0 = 0 ∧ (s g).val 0 0 = 1)
  (hd : ∀ g ∈ loc F P, (s g).val 1 1 = 1 ∨ (s g).val 1 1 = -1)
  (hi : ∀ g ∈ Ine P ⊓ Gal F, (s g).val 1 1 = 1)
include K hφ hτ hs h0 hd hi

omit hs in
lemma coef {u : G → kl l} (hz : IsOpenKernelHom (loc F P) fun g => s g * Up 1 1 (-u g)) (h1 : (s τ).val 0 1 = 1)
    (uI : ∀ g ∈ Ine P ⊓ Gal F, u g = 0) (uφ : u φ = (s φ).val 0 1) :
    ∃ b e : G → ZMod l, (∀ g, e g = 1 ∨ e g = -1) ∧ (∀ g, (s g).val 1 1 = 1 → e g = 1) ∧
      (∀ g ∈ loc F P, (s g * Up 1 1 (-u g)).val 0 1 = zmodCastToCharField l (b g) ∧ (s g * Up 1 1 (-u g)).val 1 1 = zmodCastToCharField l (e g)) ∧
      (∀ x ∈ loc F P, ∀ y ∈ loc F P, b (x * y) = b y + b x * e y ∧ e (x * y) = e x * e y) ∧
      ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ loc F P ⊓ Gal N, b g = 0 ∧ e g = 1 := by
  have hφm := LocalLiftingRing.frob_loc K.1 K.2.1 hφ
  have E := fun g (hg : g ∈ loc F P) => tw_e (h0 g hg).1 (h0 g hg).2 (u g)
  have L := line K hφ hτ hz (fun g hg => ⟨(E g hg).1, (E g hg).2.1⟩)
    (fun g hg => by rw [(E g hg).2.2.2]; exact hd g hg)
    (fun g hg => by rw [(E g (ile hg)).2.2.2]; exact hi g hg)
    (by rw [(E φ hφm).2.2.1, uφ, sub_self])
  have τ1 : (s τ * Up 1 1 (-u τ)).val 0 1 = 1 := by rw [(E τ (ile hτ.1)).2.2.1, h1, uI τ hτ.1, sub_zero]
  have ex : ∀ g, ∃ b : ZMod l, g ∈ loc F P → (s g * Up 1 1 (-u g)).val 0 1 = zmodCastToCharField l b := fun g => by
    by_cases c : g ∈ loc F P
    · obtain ⟨b, hb⟩ := L g c
      refine ⟨b, fun _ => ?_⟩
      rw [hb, τ1, mul_one]
    · exact ⟨0, fun c' => absurd c' c⟩
  choose b hb using ex
  obtain ⟨e, he⟩ : ∃ e : G → ZMod l, ∀ g, e g = if (s g).val 1 1 = 1 then 1 else -1 := ⟨_, fun _ => rfl⟩
  have pm : ∀ g, e g = 1 ∨ e g = -1 := fun g => by rw [he]; split_ifs <;> simp
  have je : ∀ g ∈ loc F P, (s g).val 1 1 = zmodCastToCharField l (e g) := fun g hg => by
    rw [he]
    rcases hd g hg with c | c
    · rw [if_pos c, map_one, c]
    · by_cases z : (-1 : kl l) = 1
      · rw [c, z, if_pos rfl, map_one]
      · rw [c, if_neg z, map_neg, map_one]
  have ji := (zmodCastToCharField l).injective
  have hE : ∀ g ∈ loc F P, (s g * Up 1 1 (-u g)).val 1 1 = zmodCastToCharField l (e g) := fun g hg => by rw [(E g hg).2.2.2, je g hg]
  refine ⟨b, e, pm, fun g h => by rw [he, if_pos h], fun g hg => ⟨hb g hg, hE g hg⟩, fun x hx y hy => ?_, ?_⟩
  · have a := mul_entries_upperTriangular (E y hy).1 (E x hx).2.1 (E x hx).1
    have hm := hz.1 x hx y hy
    simp only at hm
    rw [← hm, hb _ (mul_mem hx hy), hb x hx, hb y hy, hE y hy, hE _ (mul_mem hx hy), hE x hx] at a
    exact ⟨ji (by rw [map_add, map_mul]; exact a.1), ji (by rw [map_mul]; exact a.2)⟩
  · obtain ⟨N, fN, hN⟩ := hz.2
    refine ⟨N, fN, fun g hg => ?_⟩
    have e0 := hN g hg
    simp only at e0
    refine ⟨ji ?_, ji ?_⟩
    · rw [map_zero, ← hb g hg.1, e0]; simp
    · rw [map_one, ← hE g hg.1, e0]; simp

end

end TotallyRealModularity.H.qf
end
end

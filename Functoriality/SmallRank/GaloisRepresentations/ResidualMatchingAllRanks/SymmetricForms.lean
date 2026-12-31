import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.BrauerNesbittIrreducible
import Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.Hypotheses
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Defs
import Functoriality.SmallRank.EtaleCohomology.DworkFamily.GenericFibreModel
import Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.Polarisation
import Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.ProjectivelyRationalMatrices
import Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.ComplexConjugation
import Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.RationalPolarisation
section
open Matrix
noncomputable section
namespace DworkFamily.ResidualMatchingAllRanks.FiniteFieldSymmetricForms
open DworkFamily.C.SymmetricFormCongruence
variable {n : ℕ} {F : Type} [Field F]

theorem cong [Fintype F] (h2 : (2 : F) ≠ 0) (i0 : Fin n) (A B : Matrix (Fin n) (Fin n) F)
    (sA : Aᵀ = A) (sB : Bᵀ = B) (dA : A.det ≠ 0) (dB : B.det ≠ 0) {t : F} (ht : t ≠ 0)
    (e : B.det = t ^ 2 * A.det) : MatrixCongruent₂ A B := by
  obtain ⟨y₁, d₁, hy₁, e₁, c₁⟩ := nf h2 i0 A sA dA
  obtain ⟨y₂, d₂, hy₂, e₂, c₂⟩ := nf h2 i0 B sB dB
  have ht' : y₂ * t / y₁ ≠ 0 := div_ne_zero (mul_ne_zero hy₂ ht) hy₁
  have hd₂ : d₂ = (y₂ * t / y₁) ^ 2 * d₁ := by
    rw [e₂, e₁, e]; field_simp
  have c₃ := scale i0 (d := d₁) ht'
  rw [← hd₂] at c₃
  exact (c₁.trans c₃).trans c₂.symm

theorem reflect [Fintype F] (h2 : (2 : F) ≠ 0) (i0 : Fin n) (A : Matrix (Fin n) (Fin n) F)
    (sA : Aᵀ = A) (dA : A.det ≠ 0) :
    ∃ R : Matrix (Fin n) (Fin n) F, R.det = -1 ∧ R * A * Rᵀ = A := by
  obtain ⟨y, d, -, -, Y, hY, hYe⟩ := nf h2 i0 A sA dA
  have hu : IsUnit Y.det := isUnit_iff_ne_zero.mpr hY
  have h1 : Y⁻¹ * Y = 1 := nonsing_inv_mul Y hu
  have h3 : Yᵀ * (Y⁻¹)ᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
  have hS : diagonal (nd i0 (-1 : F)) * diagonal (nd i0 d) * (diagonal (nd i0 (-1 : F)))ᵀ
      = diagonal (nd i0 d) := by
    rw [diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : i = i0
    · subst h; simp [nd]
    · simp [nd, h]
  refine ⟨Y⁻¹ * diagonal (nd i0 (-1 : F)) * Y, ?_, ?_⟩
  · have h4 : (Y⁻¹).det * Y.det = 1 := by rw [← det_mul, h1, det_one]
    rw [det_mul, det_mul, det_diagonal_single_entry]
    linear_combination (-1 : F) * h4
  · calc Y⁻¹ * diagonal (nd i0 (-1 : F)) * Y * A * (Y⁻¹ * diagonal (nd i0 (-1 : F)) * Y)ᵀ
        = Y⁻¹ * (diagonal (nd i0 (-1 : F)) * (Y * A * Yᵀ) * (diagonal (nd i0 (-1 : F)))ᵀ)
            * (Y⁻¹)ᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = Y⁻¹ * (Y * A * Yᵀ) * (Y⁻¹)ᵀ := by rw [hYe, hS]
      _ = (Y⁻¹ * Y) * A * (Yᵀ * (Y⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [h1, h3]; simp

theorem exists_similitude_det_sq [Fintype F] (h2 : (2 : F) ≠ 0) (i0 : Fin n) {k : ℕ} (hk : n = 2 * k)
    (A B : Matrix (Fin n) (Fin n) F) (sA : Aᵀ = A) (sB : Bᵀ = B) (dA : A.det ≠ 0)
    (dB : B.det ≠ 0) {x : F} (hx : B.det = x ^ 2 * A.det) {ν : F} (hν : ν ≠ 0) :
    ∃ Y : Matrix (Fin n) (Fin n) F, Y.det ≠ 0 ∧ Y * A * Yᵀ = ν • B ∧
      Y.det ^ 2 = (ν ^ k * x) ^ 2 := by
  have hx0 : x ≠ 0 := by
    intro h
    apply dB
    rw [hx, h]
    simp
  have hdet : (ν • B).det = (ν ^ k * x) ^ 2 * A.det := by
    have h6 : ν ^ n = (ν ^ k) ^ 2 := by rw [hk, pow_mul']
    rw [det_smul, Fintype.card_fin, hx, h6]
    ring
  have hs : (ν • B)ᵀ = ν • B := by rw [transpose_smul, sB]
  have ht : ν ^ k * x ≠ 0 := mul_ne_zero (pow_ne_zero _ hν) hx0
  have hn : (ν • B).det ≠ 0 := by
    rw [hdet]; exact mul_ne_zero (pow_ne_zero _ ht) dA
  obtain ⟨Y, hY, e⟩ := cong h2 i0 A (ν • B) sA hs dA hn ht hdet
  refine ⟨Y, hY, e, ?_⟩
  have h4 := MatrixCongruent₂.det_eq e
  rw [hdet] at h4
  exact (mul_right_cancel₀ dA h4).symm

theorem exists_symmetric_congruence_det_pow_eq [Fintype F] (h2 : (2 : F) ≠ 0) (i0 : Fin n) {k m : ℕ} (hk : n = 2 * k)
    (A B : Matrix (Fin n) (Fin n) F) (sA : Aᵀ = A) (sB : Bᵀ = B) (dA : A.det ≠ 0)
    (dB : B.det ≠ 0) {x : F} (hx : B.det = x ^ 2 * A.det) {δ : F} (hδ0 : δ ≠ 0)
    (hδ : δ ^ (k * m) = -1) {s : F} (hs : s = 1 ∨ s = -1) :
    ∃ (Y : Matrix (Fin n) (Fin n) F) (ν : F), Y.det ≠ 0 ∧ ν ≠ 0 ∧ Y * A * Yᵀ = ν • B ∧
      Y.det ^ m = s * x ^ m := by
  rcases Nat.even_or_odd m with ⟨l, rfl⟩ | hm
  · have key : ∀ ν : F, ν ≠ 0 → ∃ Y : Matrix (Fin n) (Fin n) F, Y.det ≠ 0 ∧
        Y * A * Yᵀ = ν • B ∧ Y.det ^ (l + l) = ν ^ (k * (l + l)) * x ^ (l + l) := by
      intro ν hν
      obtain ⟨Y, hY, e, hd⟩ := exists_similitude_det_sq h2 i0 hk A B sA sB dA dB hx hν
      refine ⟨Y, hY, e, ?_⟩
      have h5 : Y.det ^ (l + l) = (Y.det ^ 2) ^ l := by rw [← pow_mul]; congr 1; ring
      rw [h5, hd, ← pow_mul, mul_pow, ← pow_mul, two_mul]
    rcases hs with rfl | rfl
    · obtain ⟨Y, hY, e, hd⟩ := key 1 one_ne_zero
      exact ⟨Y, 1, hY, one_ne_zero, e, by simpa using hd⟩
    · obtain ⟨Y, hY, e, hd⟩ := key δ hδ0
      exact ⟨Y, δ, hY, hδ0, e, by rw [hd, hδ]⟩
  · obtain ⟨Y, hY, e, hd⟩ := exists_similitude_det_sq h2 i0 hk A B sA sB dA dB hx (one_ne_zero (α := F))
    rw [one_smul] at e
    obtain ⟨R, hR, eR⟩ := reflect h2 i0 A sA dA
    have e' : (Y * R) * A * (Y * R)ᵀ = Y * A * Yᵀ := by
      calc (Y * R) * A * (Y * R)ᵀ = Y * (R * A * Rᵀ) * Yᵀ := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = Y * A * Yᵀ := by rw [eR]
    have hd' : Y.det = x ∨ Y.det = -x := by
      have := sq_eq_sq_iff_eq_or_eq_neg.1 hd
      simpa using this
    have hsm : s ^ m = s := by
      rcases hs with rfl | rfl
      · simp
      · exact hm.neg_one_pow
    have fin : ∀ Z : Matrix (Fin n) (Fin n) F, Z * A * Zᵀ = B → Z.det = s * x →
        ∃ (Y : Matrix (Fin n) (Fin n) F) (ν : F), Y.det ≠ 0 ∧ ν ≠ 0 ∧ Y * A * Yᵀ = ν • B ∧
          Y.det ^ m = s * x ^ m := by
      intro Z hZ hz
      have hx0 : x ≠ 0 := by
        intro h
        apply dB
        rw [hx, h]
        simp
      have hs0 : s ≠ 0 := by
        rcases hs with rfl | rfl
        · exact one_ne_zero
        · exact neg_ne_zero.2 one_ne_zero
      refine ⟨Z, 1, by rw [hz]; exact mul_ne_zero hs0 hx0, one_ne_zero, by rw [one_smul, hZ], ?_⟩
      rw [hz, mul_pow, hsm]
    have hYR : (Y * R).det = -Y.det := by rw [det_mul, hR]; ring
    have e2 : (Y * R) * A * (Y * R)ᵀ = B := e'.trans e
    rcases hs with rfl | rfl <;> rcases hd' with h | h
    · exact fin Y e (by rw [h]; ring)
    · exact fin (Y * R) e2 (by rw [hYR, h]; ring)
    · exact fin (Y * R) e2 (by rw [hYR, h]; ring)
    · exact fin Y e (by rw [h]; ring)

end DworkFamily.ResidualMatchingAllRanks.FiniteFieldSymmetricForms
end
end
section
open Matrix
noncomputable section
namespace DworkFamily.ResidualMatchingAllRanks

theorem exists_rational_similitude_det_class (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (n f : ℕ)
    (J J' : Matrix (Fin n) (Fin n) K) (hp : p ≠ 2) (hf : 0 < f) (hn : 0 < n) (he : Even n)
    (hdv : n ∣ p ^ f - 1)
    (hJ : DworkFamily.C.Fix (p ^ f) J) (hJ' : DworkFamily.C.Fix (p ^ f) J') (sJ : Jᵀ = J) (sJ' : J'ᵀ = J')
    (dJ : J.det ≠ 0) (dJ' : J'.det ≠ 0) (x : K) (hxq : x ^ (p ^ f) = x)
    (hx : x ^ 2 = J'.det / J.det)
    (z : K) (hz : z ^ 2 = (x ^ 2) ^ ((p ^ f - 1) / n)) :
    ∃ (Y : Matrix (Fin n) (Fin n) K) (ν : K), DworkFamily.C.Fix (p ^ f) Y ∧ Y.det ≠ 0 ∧ ν ≠ 0 ∧
      ν ^ (p ^ f) = ν ∧ Y * J * Yᵀ = ν • J' ∧ Y.det ^ ((p ^ f - 1) / n) = z := by
  have hpp : p.Prime := Fact.out
  let k : Subfield K := (iterateFrobenius K p f).eqLocusField (RingHom.id K)
  have hk : ∀ x : K, x ∈ k ↔ x ^ p ^ f = x := fun x => Iff.rfl
  have hq : 1 < p ^ f := Nat.one_lt_pow hf.ne' hpp.one_lt
  have hfin : Finite k := by
    have h0 := FiniteField.X_pow_card_sub_X_ne_zero K hq
    refine Set.Finite.to_subtype ((Polynomial.finite_setOfPred_isRoot h0).subset ?_)
    intro x hx
    have := (hk x).1 hx
    simp [Polynomial.IsRoot, this]
  let _ : Fintype k := Fintype.ofFinite k
  have h2 : (2 : k) ≠ 0 := by
    intro h
    have h3 : (2 : K) = 0 := by
      have := congrArg k.subtype h
      rwa [map_ofNat, map_zero] at this
    have h4 : ((2 : ℕ) : K) = 0 := by exact_mod_cast h3
    have h5 := (CharP.cast_eq_zero_iff K p 2).1 h4
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h5)
  obtain ⟨r, hr⟩ : Odd (p ^ f) := (hpp.odd_of_ne_two hp).pow
  obtain ⟨c, hc'⟩ := he
  have hc : n = 2 * c := by omega
  obtain ⟨m, hm⟩ := hdv
  have hmm : (p ^ f - 1) / n = m := by rw [hm]; exact Nat.mul_div_cancel_left m hn
  rw [hmm] at hz ⊢
  have hrc : r = c * m := by
    have h1 : 2 * r = 2 * (c * m) := by
      rw [← Nat.mul_assoc, ← hc, ← hm, hr]; omega
    omega
  have hr0 : 0 < r := by omega
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) hr0
  have hδq : δ ^ p ^ f = δ := by
    rw [hr, pow_succ, pow_mul', hδ]
    simp
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    rw [zero_pow hr0.ne'] at hδ
    exact neg_ne_zero.2 one_ne_zero hδ.symm
  let J₀ : Matrix (Fin n) (Fin n) k := fun i j => ⟨J i j, (hk _).2 (hJ i j)⟩
  let J₀' : Matrix (Fin n) (Fin n) k := fun i j => ⟨J' i j, (hk _).2 (hJ' i j)⟩
  have m₀ : k.subtype.mapMatrix J₀ = J := by ext i j; rfl
  have m₀' : k.subtype.mapMatrix J₀' = J' := by ext i j; rfl
  have t₀ : J₀ᵀ = J₀ := by
    ext i j
    exact congrFun (congrFun sJ i) j
  have t₀' : J₀'ᵀ = J₀' := by
    ext i j
    exact congrFun (congrFun sJ' i) j
  have c₀ : k.subtype J₀.det = J.det := by rw [RingHom.map_det, m₀]
  have c₀' : k.subtype J₀'.det = J'.det := by rw [RingHom.map_det, m₀']
  have d₀ : J₀.det ≠ 0 := by
    intro h
    apply dJ
    rw [← c₀, h, map_zero]
  have d₀' : J₀'.det ≠ 0 := by
    intro h
    apply dJ'
    rw [← c₀', h, map_zero]
  let x₀ : k := ⟨x, (hk _).2 hxq⟩
  let δ₀ : k := ⟨δ, (hk _).2 hδq⟩
  have hx₀ : J₀'.det = x₀ ^ 2 * J₀.det := by
    apply k.subtype.injective
    rw [map_mul, map_pow, c₀, c₀']
    exact ((eq_div_iff dJ).1 hx).symm
  have hδ₀ : δ₀ ^ (c * m) = -1 := by
    apply k.subtype.injective
    rw [map_pow, map_neg, map_one, ← hrc]
    exact hδ
  have hδ₀0 : δ₀ ≠ 0 := by
    intro h
    exact hδ0 (congrArg k.subtype h)
  have main : ∀ s : k, (s = 1 ∨ s = -1) → z = k.subtype s * x ^ m →
      ∃ (Y : Matrix (Fin n) (Fin n) K) (ν : K), DworkFamily.C.Fix (p ^ f) Y ∧ Y.det ≠ 0 ∧ ν ≠ 0 ∧
        ν ^ (p ^ f) = ν ∧ Y * J * Yᵀ = ν • J' ∧ Y.det ^ m = z := by
    intro s hs hzs
    obtain ⟨Y, ν, hY, hν, e, hd⟩ :=
      FiniteFieldSymmetricForms.exists_symmetric_congruence_det_pow_eq h2 (⟨0, hn⟩ : Fin n) hc J₀ J₀' t₀ t₀' d₀ d₀' hx₀ hδ₀0 hδ₀ hs
    refine ⟨k.subtype.mapMatrix Y, (ν : K), fun i j => (hk _).1 (Y i j).2, ?_, ?_,
      (hk _).1 ν.2, ?_, ?_⟩
    · rw [← RingHom.map_det]
      simpa using hY
    · simpa using hν
    · have e2 : k.subtype.mapMatrix Y * k.subtype.mapMatrix J₀ * k.subtype.mapMatrix Yᵀ
          = k.subtype.mapMatrix (ν • J₀') := by rw [← map_mul, ← map_mul, e]
      have e3 : k.subtype.mapMatrix (ν • J₀') = (ν : K) • J' := by
        rw [← m₀']
        ext i j
        simp
      rw [← e3, ← e2, m₀]
      rfl
    · rw [← RingHom.map_det, ← map_pow, hd, map_mul, map_pow, hzs]
      rfl
  have hzz : z ^ 2 = (x ^ m) ^ 2 := by rw [hz, ← pow_mul, ← pow_mul, Nat.mul_comm]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hzz with h | h
  · exact main 1 (Or.inl rfl) (by rw [map_one, one_mul]; exact h)
  · exact main (-1) (Or.inr rfl) (by rw [map_neg, map_one, neg_one_mul]; exact h)

end DworkFamily.ResidualMatchingAllRanks
end
end

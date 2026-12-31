import ZilberPink.Siegel.AuxiliaryFunction.Steps.Part06

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.ScaleAuxiliaryFunction
open Polynomial

def PolynomiallyBounded (f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ W, 2 ≤ W → f W ≤ W ^ c
theorem PolynomiallyBounded.mul {f g : ℕ → ℕ} : PolynomiallyBounded f → PolynomiallyBounded g → PolynomiallyBounded fun W => f W * g W
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b, fun W h => by rw [pow_add]; exact Nat.mul_le_mul (ha W h) (hb W h)⟩
theorem PolynomiallyBounded.pow {f : ℕ → ℕ} (k : ℕ) : PolynomiallyBounded f → PolynomiallyBounded fun W => f W ^ k
  | ⟨a, ha⟩ => ⟨a * k, fun W h => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha W h) k⟩
def Bd (x : ℝ) (Y : ℕ) : Prop := 0 ≤ x ∧ x ≤ 2 ^ Y
theorem Bd.mul {x y : ℝ} {a b : ℕ} (h : Bd x a) (h' : Bd y b) : Bd (x * y) (a + b) :=
  ⟨mul_nonneg h.1 h'.1, by rw [pow_add]; exact mul_le_mul h.2 h'.2 h'.1 (by positivity)⟩
theorem Bd.pow {x : ℝ} {a k m : ℕ} (h : Bd x a) (hk : k ≤ m) : Bd (x ^ k) (a * m) :=
  ⟨pow_nonneg h.1 k, (pow_le_pow_left₀ h.1 h.2 k).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left a hk))⟩
theorem Bd.nat {m Y : ℕ} (h : m ≤ Y) : Bd m Y :=
  ⟨by positivity, by exact_mod_cast h.trans Nat.lt_two_pow_self.le⟩
theorem Bd.tp (Y : ℕ) : Bd (2 ^ Y) Y := ⟨by positivity, le_rfl⟩
theorem Bd.two (Y : ℕ) : Bd (2 * 2 ^ Y) (Y + 1) := ⟨by positivity, by rw [pow_succ']⟩
theorem Bd.le {x : ℝ} {a b : ℕ} (h : Bd x a) (l : a ≤ b) : x ≤ 2 ^ b := h.2.trans (pow_le_pow_right₀ one_le_two l)

variable {L : Type} [Field L] [CharZero L] {n : ℕ}

theorem lin (sg : SiegelLemmaRows) {μ τ : Type} [Fintype μ] [Fintype τ] {y : Fin n → L} (hy : AlgebraicIndependent ℚ y)
    (c : μ → τ → L) (G : μ → τ → MvPolynomial (Fin n) ℚ) (F : μ → τ → MvPolynomial (Fin n) ℤ) (α β : τ → L)
    (hα : ∀ t, α t ≠ 0) (hβ : ∀ t, β t ≠ 0) (hG : ∀ m t, jQ y (G m t) = α t * c m t)
    (hF : ∀ m t, intPolyEval y (F m t) = β t * c m t) {D B : ℕ} (hD : ∀ m t i, (G m t).degreeOf i ≤ D) (b1 : 1 ≤ B)
    (hB : ∀ m t s, |(F m t).coeff s| ≤ B) (hc : Fintype.card τ * (D + 1) ^ n < Fintype.card μ) :
    ∃ x : μ → ℤ, x ≠ 0 ∧ (∀ t, ∑ m, x m * c m t = 0) ∧
      ∀ m, |x m| ≤ ((Fintype.card μ * B) ^ Fintype.card μ : ℕ) := by
  classical
  let A : Matrix (τ × (Fin n → Fin (D + 1))) μ ℚ := fun r m =>
    (G m r.1).coeff (Finsupp.equivFunOnFinite.symm fun i => (r.2 i : ℕ))
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A.mulVecLin) (by simpa using hc))
  have h1 : ∀ t, ∑ m, MvPolynomial.C (x m) * G m t = 0 := fun t => by
    ext s
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero]
    by_cases hs : ∀ i, s i ≤ D
    · have := congrFun (LinearMap.mem_ker.1 hx) (t, fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩)
      change ∑ m, (G m t).coeff (Finsupp.equivFunOnFinite.symm ⇑s) * x m = 0 at this
      simpa [mul_comm] using this
    · refine Finset.sum_eq_zero fun m _ => ?_
      rw [MvPolynomial.notMem_support_iff.1 fun h => hs fun i =>
        (MvPolynomial.monomial_le_degreeOf i h).trans (hD m t i), mul_zero]
  have h2 : ∀ t, ∑ m, (x m : L) * c m t = 0 := fun t => by
    have := congrArg (jQ y) (h1 t)
    simp only [map_sum, map_mul, hG, map_zero, mul_left_comm _ (α t), ← Finset.mul_sum] at this
    simpa using (mul_eq_zero.1 this).resolve_left (hα t)
  have h3 : ∀ t, ∑ m, MvPolynomial.C (x m) * MvPolynomial.map (algebraMap ℤ ℚ) (F m t) = 0 := fun t =>
    algebraicIndependent_iff_injective_aeval.1 hy (by
      simp only [map_sum, map_mul, MvPolynomial.aeval_map_algebraMap, ← jZ_eq_aeval, hF, map_zero,
        mul_left_comm _ (β t), ← Finset.mul_sum]
      exact mul_eq_zero_of_right _ (by simpa using h2 t))
  obtain ⟨z, z0, hz, hb⟩ := sg (τ × (Fin n →₀ ℕ)) μ (fun r m => (F m r.1).coeff r.2) B b1 (fun r m => hB m r.1 r.2)
    ⟨x, x0, fun r => by
      have := congrArg (fun p : MvPolynomial (Fin n) ℚ => p.coeff r.2) (h3 r.1)
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at this
      simpa [mul_comm] using this⟩
  refine ⟨z, z0, fun t => ?_, hb⟩
  have h4 : ∑ m, MvPolynomial.C (z m) * F m t = 0 := by
    ext s
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    simpa [mul_comm] using hz (t, s)
  have := congrArg (intPolyEval y) h4
  simp only [map_sum, map_mul, hF, map_zero, mul_left_comm _ (β t), ← Finset.mul_sum] at this
  simpa using (mul_eq_zero.1 this).resolve_left (hβ t)

theorem vandermonde_auxiliary {ι Γ : Type} [DecidableEq ι] [LinearOrderedCommGroupWithZero Γ] {v : Valuation L Γ} (B : Finset ι)
    (a r : ι → L) (hr : ∀ i, v (r i) ≤ 1) {γ : Γ} (h : ∀ k < B.card, v (∑ i ∈ B, a i * r i ^ k) ≤ γ) {i₀ : ι}
    (hi : i₀ ∈ B) : v (a i₀ * ∏ σ ∈ B.erase i₀, (r i₀ - r σ)) ≤ γ := by
  have key : ∀ (S : Finset ι) (k : ℕ), S.card + k < B.card →
      v (∑ i ∈ B, a i * (∏ σ ∈ S, (r i - r σ)) * r i ^ k) ≤ γ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro k hk; simpa using h k (by simpa using hk)
    | insert s S hs ih =>
      intro k hk
      rw [Finset.card_insert_of_notMem hs] at hk
      have e : ∑ i ∈ B, a i * (∏ σ ∈ insert s S, (r i - r σ)) * r i ^ k =
          ∑ i ∈ B, a i * (∏ σ ∈ S, (r i - r σ)) * r i ^ (k + 1) -
            r s * ∑ i ∈ B, a i * (∏ σ ∈ S, (r i - r σ)) * r i ^ k := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.prod_insert hs]; ring
      rw [e]
      refine v.map_sub_le (ih _ (by omega)) ?_
      rw [v.map_mul]; exact (mul_le_of_le_one_left' (hr s)).trans (ih _ (by omega))
  have := key (B.erase i₀) 0 (Finset.card_erase_lt_of_mem hi)
  rwa [Finset.sum_eq_single_of_mem i₀ hi fun i h1 h2 => by
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h2, h1⟩) (sub_self _)]; simp, pow_zero, mul_one] at this

theorem linearIndependent_congr_of_forall_eq {ι : Type} {f g : ι → L} (h : LinearIndependent ℚ f) (e : ∀ i, f i = g i) :
    LinearIndependent ℚ g := funext e ▸ h

theorem pow_indep {K : Type} [Field K] [Algebra K L] (u : L) (c : Fin (minpoly K u).natDegree → K)
    (h : ∑ k, algebraMap K L (c k) * u ^ (k : ℕ) = 0) (k : Fin (minpoly K u).natDegree) : c k = 0 :=
  Fintype.linearIndependent_iff.1 (linearIndependent_pow (K := K) u) c (by simpa only [Algebra.smul_def] using h) k

theorem mon_zero {σ : Type} [Fintype σ] [DecidableEq σ] {T : σ → L} (hT : AlgebraicIndependent ℚ T) (u : L) (D : ℕ)
    (z : (σ → Fin D) × Fin (deg T u) → ℤ) (h : ∑ m, (z m : L) * ((∏ i, T i ^ (m.1 i : ℕ)) * u ^ (m.2 : ℕ)) = 0) :
    z = 0 := by
  have h1 : LinearIndependent ℚ fun m : σ → Fin D => ∏ i, T i ^ (m i : ℕ) :=
    linearIndependent_congr_of_forall_eq (((MvPolynomial.basisMonomials σ ℚ).linearIndependent.map' (MvPolynomial.aeval T).toLinearMap
      (LinearMap.ker_eq_bot.2 (algebraicIndependent_iff_injective_aeval.1 hT))).comp
      (fun m : σ → Fin D => Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) fun m m' e =>
        funext fun i => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective e) i)) fun m => by
      simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
  funext m
  rw [Fintype.sum_prod_type_right] at h
  simp only [← mul_assoc, ← Finset.sum_mul] at h
  have h2 : ∑ a : σ → Fin D, (z (a, m.2) : L) * ∏ i, T i ^ (a i : ℕ) = 0 := congrArg Subtype.val
    (pow_indep (K := K0 T) u (fun k => ⟨∑ a : σ → Fin D, (z (a, k) : L) * ∏ i, T i ^ (a i : ℕ), sum_mem fun a _ =>
      mul_mem (intCast_mem _ _) (prod_mem fun i _ => pow_mem (T_K0 T i) _)⟩) h m.2)
  have := Fintype.linearIndependent_iff.1 h1 (fun a => (z (a, m.2) : ℚ)) (by simpa [Algebra.smul_def] using h2) m.1
  exact_mod_cast this

end SiegelZilberPink.ScaleAuxiliaryFunction

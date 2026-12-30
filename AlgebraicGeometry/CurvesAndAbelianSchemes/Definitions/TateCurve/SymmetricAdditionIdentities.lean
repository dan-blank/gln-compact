import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.TateCurve.XCoordinateMultiplicativeStructure

set_option autoImplicit false

set_option linter.unusedSectionVars false

open scoped NNReal
open IsUltrametricDist Filter Finset

namespace TateCurve

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

section AuxiliaryUnitFamily

variable {q : K}

noncomputable def auxiliaryUnit (q : K) (n : ℕ) : K := 1 + q ^ (n + 1)

lemma nnnorm_auxiliaryUnit (_hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℕ) :
    ‖auxiliaryUnit q n‖₊ = 1 := by
  have hpow : ‖q ^ (n + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero n)
  have hpowlt : ‖q ^ (n + 1)‖₊ < 1 := by exact_mod_cast hpow
  have hne : ‖(1 : K)‖₊ ≠ ‖q ^ (n + 1)‖₊ := by
    rw [nnnorm_one]
    exact ne_of_gt hpowlt
  unfold auxiliaryUnit
  rw [nnnorm_add_eq_max_of_nnnorm_ne_nnnorm hne, nnnorm_one]
  exact max_eq_left (le_of_lt hpowlt)

lemma norm_auxiliaryUnit (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℕ) :
    ‖auxiliaryUnit q n‖ = 1 := by
  have h := nnnorm_auxiliaryUnit hq0 hq n
  rw [← coe_nnnorm, h, NNReal.coe_one]

lemma auxiliaryUnit_ne_zero (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℕ) :
    auxiliaryUnit q n ≠ 0 := by
  intro h
  have h1 := norm_auxiliaryUnit hq0 hq n
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

lemma auxiliaryUnit_ne_one (hq0 : q ≠ 0) (n : ℕ) : auxiliaryUnit q n ≠ 1 := by
  unfold auxiliaryUnit
  intro h
  have h1 : q ^ (n + 1) = 0 := by
    have h2 := congrArg (fun z => z - 1) h
    simpa using h2
  exact pow_ne_zero (n + 1) hq0 h1

private lemma pow_succ_ne_of_lt (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a b : ℕ} (hab : a < b) :
    q ^ (a + 1) ≠ q ^ (b + 1) := by
  intro h
  have hfac : q ^ (b + 1) = q ^ (a + 1) * q ^ (b - a) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hfac] at h
  have hqa : q ^ (a + 1) ≠ 0 := pow_ne_zero _ hq0
  nth_rewrite 1 [← mul_one (q ^ (a + 1))] at h
  have h1 : (1 : K) = q ^ (b - a) := mul_left_cancel₀ hqa h
  have h2 : ‖q ^ (b - a)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
  rw [← h1, norm_one] at h2
  exact lt_irrefl _ h2

lemma auxiliaryUnit_injective (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Function.Injective (auxiliaryUnit q) := by
  intro a b hab
  unfold auxiliaryUnit at hab
  have hpow : q ^ (a + 1) = q ^ (b + 1) := by
    have h := congrArg (fun z => z - 1) hab
    simpa using h
  by_contra hne
  rcases Nat.lt_or_ge a b with h | h
  · exact pow_succ_ne_of_lt hq0 hq h hpow
  · have hba : b < a := by omega
    exact pow_succ_ne_of_lt hq0 hq hba hpow.symm

end AuxiliaryUnitFamily

section LaurentVanishing

lemma laurent_eval_eq_zero_of_infinite_roots {s : Finset ℤ} {a : ℤ → K} {S : Set K}
    (hS : S.Infinite) (hS0 : ∀ v ∈ S, v ≠ 0)
    (hvan : ∀ v ∈ S, ∑ j ∈ s, a j * v ^ j = 0) :
    ∀ v : K, v ≠ 0 → ∑ j ∈ s, a j * v ^ j = 0 := by
  classical

  set D : ℕ := s.sup fun j => (-j).toNat with hD
  have hDle : ∀ j ∈ s, (0 : ℤ) ≤ j + (D : ℤ) := by
    intro j hj
    have h1 : (-j).toNat ≤ D := Finset.le_sup (f := fun j => (-j).toNat) hj
    omega

  set p : Polynomial K := ∑ j ∈ s, Polynomial.C (a j) * Polynomial.X ^ (j + (D : ℤ)).toNat
    with hp

  have heval : ∀ v : K, v ≠ 0 → p.eval v = (∑ j ∈ s, a j * v ^ j) * v ^ D := by
    intro v hv
    rw [hp, Polynomial.eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have h0 : (0 : ℤ) ≤ j + (D : ℤ) := hDle j hj
    have h1 : v ^ ((j + (D : ℤ)).toNat) = v ^ (j + (D : ℤ)) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg h0]
    rw [h1, zpow_add₀ hv, zpow_natCast]
    ring

  have hp0 : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p (hS.mono ?_)
    intro v hvS
    have h1 := heval v (hS0 v hvS)
    have h2 : p.eval v = 0 := by
      rw [h1, hvan v hvS, zero_mul]
    exact h2

  intro v hv
  have h1 := heval v hv
  rw [hp0, Polynomial.eval_zero] at h1
  have hvD : v ^ D ≠ 0 := pow_ne_zero _ hv
  rcases mul_eq_zero.mp h1.symm with h | h
  · exact h
  · exact absurd h hvD

end LaurentVanishing

section AuxiliaryUnitExtension

variable {q : K}

noncomputable def auxiliaryEvalRows (s : ℕ → ℕ → Finset ℤ) (a : ℕ → ℕ → ℤ → K) (v : K) :
    ℕ → ℕ → K :=
  fun M k => ∑ j ∈ s M k, a M k j * v ^ j

end AuxiliaryUnitExtension

end TateCurve

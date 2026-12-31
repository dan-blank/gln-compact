import ForMathlib.LFunction.Artin.Frobenius
import ForMathlib.Representation.Character
later_mathlib

open IsDedekindDomain LSeries Module Complex
open scoped BigOperators

namespace NumberField

variable {K : Type*} (L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {G : Type*} [Group G] [Fintype G] [MulSemiringAction G L]

noncomputable def artinVonMangoldt : (G → ℂ) →+ ℕ → ℂ :=
  .mk' (fun χ n => 𝔼 σ, χ σ * frobeniusVonMangoldt L σ n) fun _ _ =>
    funext fun n => by simp [add_mul, Finset.expect_add_distrib]

noncomputable def artinLSeries (χ : G → ℂ) (s : ℂ) : ℂ := ofLogDeriv (artinVonMangoldt L χ) s

omit [Fintype G] in
theorem isBigO_frobeniusVonMangoldt (σ : G) :
    (fun n => (frobeniusVonMangoldt L σ n : ℂ)) =O[⊤] ⇑ArithmeticFunction.vonMangoldt :=
  .of_const_mul_right <| .of_norm_le fun n =>
    (Complex.norm_of_nonneg (frobeniusVonMangoldt_nonneg L σ n)).trans_le
      (frobeniusVonMangoldt_le L σ n)

theorem isBigO_artinVonMangoldt (χ : G → ℂ) :
    artinVonMangoldt L χ =O[⊤] ⇑ArithmeticFunction.vonMangoldt :=
  (Asymptotics.IsBigO.fun_sum fun σ _ => (isBigO_frobeniusVonMangoldt L σ).const_mul_left (χ σ))
    |>.const_mul_left _ |>.congr_left fun _ => (NNRat.smul_def ..).symm

noncomputable def artinPrimeError (χ : G → ℂ) (Q : ℕ) (q u : ℝ) : ℂ :=
  𝔼 σ, χ σ * (primeError (roughPart Q (frobeniusVonMangoldt L σ)) q u * exp (u / 2))

open Mellin in
variable {L} in
theorem hasLaplaceSingularPart_artinPrimeError {χ : G → ℂ} {r : ℤ} (mean : 𝔼 σ, χ σ = r) {f : ℂ → ℂ}
    (eq : ∀ s : ℂ, 1 < s.re → f s = (s - 1) ^ r * artinLSeries L χ s) {Q : ℕ} {q : ℝ} (hq : 1 < q)
    (hQ : (2 * q) ^ 2 ≤ Q) :
    HasLaplaceSingularPart (artinPrimeError L χ Q q)
      (-autocorrelationTransform q * logDeriv f) := by
  let a := roughPart Q (artinVonMangoldt L χ)
  let b (σ : G) := roughPart Q (frobeniusVonMangoldt L σ)
  have a_eq (m) : a m = 𝔼 σ, χ σ * b σ m := by
    by_cases mem : m ∈ (Q + 1).smoothNumbers <;> simp [a, b, mem, artinVonMangoldt]
  have termwise (t : ℝ) (pos : 0 < t) :
      ∑' m : ℕ, a m * autocorrelation q (m / t) = 𝔼 σ,
        χ σ * (∑' m : ℕ, b σ m * autocorrelation q (m / t) : ℝ) := by
    let S := Finset.Iic ⌊2 * q * t⌋₊
    have vanishes (m : ℕ) (hm : m ∉ S) : autocorrelation q (m / t) = 0 := by
      contrapose! hm
      exact Finset.mem_Iic.2 (Nat.le_floor ((div_le_iff₀ pos).1 (le_of_autocorrelation_ne_zero hm)))
    calc _ = ∑ m ∈ S, a m * autocorrelation q (m / t) :=
          tsum_eq_sum (by simp +contextual [vanishes])
      _ = 𝔼 σ, χ σ * (∑ m ∈ S, b σ m * autocorrelation q (m / t) : ℝ) := by
          simp [a_eq, Finset.mul_sum, Finset.expect_sum_comm, Finset.expect_mul, mul_assoc]
      _ = _ := by simp +contextual [tsum_eq_sum (s := S), vanishes]
  let K := autocorrelationTransform q
  have split (u : ℝ) := calc artinPrimeError L χ Q q u
    _ = 𝔼 σ, χ σ * ((∑' m : ℕ, b σ m * autocorrelation q (m / u.exp) : ℝ) - K 1 * (exp u + 1)) := by
        simp [artinPrimeError, primeError, b, K, autocorrelationTransform_one hq]
    _ = ∑' m : ℕ, a m * autocorrelation q (m / u.exp) + -r * (K 1 * exp (1 * u)) +
      -r * K 1 * 1 := by
        simp only [termwise _ u.exp_pos, mul_sub, Finset.expect_sub_distrib,
          ← Finset.expect_mul, mean,
          one_mul]
        ring
  have series := hasLaplaceSingularPart_tsum_mul_autocorrelation (isBigO_artinVonMangoldt L χ) hq hQ
  have pole : HasLaplaceSingularPart (fun u => K 1 * exp (1 * u)) fun s => K s / (s - 1) :=
    .const_mul_exp (differentiable_autocorrelationTransform q) le_rfl
  rw [funext split]
  refine ((series.add_mul _ pole).add_mul _ .one).congr fun s hs => ?_
  calc K s * LSeries (artinVonMangoldt L χ) s + -r * (K s / (s - 1)) + -r * K 1 * 0
      = -K s * (r / (s - 1) - LSeries (artinVonMangoldt L χ) s) := by ring
    _ = -K s * logDeriv f s := by
        rw [logDeriv_eq_of_eq_zpow_mul_ofLogDeriv (isBigO_artinVonMangoldt L χ) eq hs]

theorem artinVonMangoldt_inducedClassFun (H : Subgroup G) [Fintype H] (φ : H → ℂ) :
    artinVonMangoldt L (H.inducedClassFun φ) = artinVonMangoldt L φ := by
  ext n
  exact H.expect_inducedClassFun_mul φ fun σ τ => by rw [frobeniusVonMangoldt_conj]

variable (K) [IsGaloisGroup G K L]

theorem artinVonMangoldt_one : artinVonMangoldt L (fun _ : G => 1) =
    fun n => (vonMangoldt K n : ℂ) :=
  funext fun n => by
    simp [artinVonMangoldt, Fintype.expect_eq_sum_div_card, ← ofReal_sum,
      sum_frobeniusVonMangoldt K]

theorem artinLSeries_one {s : ℂ} (hs : 1 < s.re) :
    artinLSeries L (fun _ : G => 1) s = dedekindZeta K s := by
  rw [artinLSeries, artinVonMangoldt_one K, dedekindZeta_eq_ofLogDeriv_vonMangoldt K hs]

variable {K L}

end NumberField

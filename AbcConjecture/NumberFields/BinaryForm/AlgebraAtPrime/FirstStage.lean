module
public import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.FirstStageStatement
public import AbcConjecture.Foundations.WittJets.WittPolynomials.PowerLocus.MonomialFactors

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm.AlgebraAtPrime
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.BinaryForm

namespace FirstStageOf

section general
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem mem_dLe_of_le {x y : ℝ} {Q : O K dep} (hQ : Q ∈ weightedDegreeLE p dep K ω x) (h : x ≤ y) : Q ∈ weightedDegreeLE p dep K ω y :=
  mem_dLe.2 fun a ha => (mem_dLe.1 hQ a ha).trans h

theorem mem_mul_of_le {M M' N N' : Submodule K (O K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : O K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem dLe_mono {x y : ℝ} (h : x ≤ y) : weightedDegreeLE p dep K ω x ≤ weightedDegreeLE p dep K ω y := fun _ hQ => mem_dLe_of_le hQ h

end general

section copies
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem bar_X_mem_dLe {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (y : ι) :
    bar p (fun _ : ι => m + 1) K (X y) ∈ weightedDegreeLE p (fun _ : ι => m + 1) K 1 1 := by
  simpa using PowerLocus.dLe_of_dEq (bar_mem_dEq (p := p) (dep := fun _ : ι => m + 1) (K := K)
    (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X K y))

end copies

section copies2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Fact p.Prime] in
theorem mem_null_succ {ι κ φ : Type} {n k : ℕ} {rr : Pt p κ (O K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → O K fun _ : ι => n} {j : ℕ} {x : O K fun _ : ι => n}
    (h1 : x ∈ weightedDegreeLE p (fun _ : ι => n) K 1 k) (h2 : x ∈ weightedDegreeLE p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ null₀ p K n k rr ⊔ AbcNumberFields.null p K n k rr τ γ U j) *
      weightedDegreeLE p (fun _ : ι => n) K 1 k) :
    x ∈ AbcNumberFields.null p K n k rr τ γ U (j + 1) := by
  rw [AbcNumberFields.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

end copies2

theorem size_facts {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    d * sizeBound 1 q r s l m κ ≤ sizeBound d q r s l m κ ∧
    2 * oneCap q r s l m κ + betaExp r s l m + κ + aExp q s l m ≤ sizeBound 1 q r s l m κ / 2 ∧
    leadExp s l m + 2 * oneCap q r s l m κ ≤ sizeBound 1 q r s l m κ := by
  have hB : stageExp 1 q s l m κ (1 + 1) ≤ stageExp d q s l m κ (d + 1) := by
    simp only [stageExp]
    refine Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by norm_num) (by omega : 1 + 1 ≤ d + 1)).trans
      (Nat.pow_le_pow_left (by omega) _))
  have hκ : κ ≤ stageExp 1 q s l m κ (1 + 1) := by
    simp only [stageExp, stepBase]
    rw [show (8 * 1) ^ (1 + 1) = 64 by norm_num]; omega
  have hlead : leadExp s l m ≤ aExp q s l m := by
    unfold aExp leadPow; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hbeta : betaExp r s l m ≤ r * clearExp s l m := by
    have h1 : betaExp r s l m ≤ r * (TT m * l) := by
      unfold betaExp
      calc TT m * ((r - 1) * l - (s + 1) * r) ≤ TT m * (r * l) :=
            Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
        _ = r * (TT m * l) := by ring
    have h2 : TT m * l ≤ clearExp s l m := by
      unfold clearExp degBound
      have e : 2 * TT m * (l + s) = TT m * l + (TT m * l + 2 * TT m * s) := by ring
      calc TT m * l ≤ 2 * TT m * (l + s) := by rw [e]; exact Nat.le_add_right _ _
        _ ≤ (m + 1) * (2 * TT m * (l + s)) := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  set X₁ := leadPow q m + clearExp s l m + aExp q s l m + stageExp 1 q s l m κ (1 + 1) with hX₁
  have hr4 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hbP : betaExp r s l m ≤ r ^ 4 * X₁ := hbeta.trans (Nat.mul_le_mul hr4 (by omega))
  have hXP : X₁ ≤ r ^ 4 * X₁ := Nat.le_mul_of_pos_left _ (by positivity)
  have hPq : r ^ 4 * X₁ ≤ q * (r ^ 4 * X₁) := Nat.le_mul_of_pos_left _ (by omega)
  have hS1 : sizeBound 1 q r s l m κ = 100 * (q * (r ^ 4 * X₁)) := by
    simp only [sizeBound, hX₁]; ring
  have hSd : sizeBound d q r s l m κ = 100 * d * q * r ^ 4 *
      (leadPow q m + clearExp s l m + aExp q s l m + stageExp d q s l m κ (d + 1)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hS1, hSd]
    have : X₁ ≤ leadPow q m + clearExp s l m + aExp q s l m + stageExp d q s l m κ (d + 1) := by omega
    calc d * (100 * (q * (r ^ 4 * X₁))) = 100 * d * q * r ^ 4 * X₁ := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · unfold oneCap; rw [hS1]; omega
  · unfold oneCap; rw [hS1]; omega

end FirstStageOf

end AbcNumberFields.BinaryForm.AlgebraAtPrime

module

public import AbcConjecture.Foundations.JetTheory.Lifts.RationalCurve.IntegralData
public import AbcConjecture.Foundations.JetTheory.Lifts.RationalCurve.NodeCounting
public import AbcConjecture.Foundations.JetTheory.Lifts.RationalCurve.ParameterSizes

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Step
open HCone LeaveOne

variable {A : Arith} {d : Degree A} {C : ℝ} {C₀ : ℕ}

structure Label (d : Degree A) (C₀ : ℕ) (s : Sc) (y G : A.M.F) (R D : ℝ) (r : ℕ) (z₀ : A.M.F) : Prop where
  low : R + 3 * s.lam * s.t ≤ r * s.th 16
  high : (r : ℝ) * s.th 16 ≤ R + 3 * s.lam * s.t + s.ti 16
  fin : A.Fin' z₀
  mesh : OnMesh z₀ (s.th 16) (r * s.th 16)
  ht : d.D z₀ ≤ D
  mean : |z₀.mean| ≤ 2 * s.ti 16
  near : dist z₀ (y ⊞₂ hiN s.eta s.lam • G) ≤ 3 * s.ti 16
  red : Most (s.ti 16) fun p : PrimeWindow₂ C₀ s.J =>
    dist (A.reduceFiltration p.1 z₀) (A.reduceFiltration p.1 y ⊞₂ hiN s.eta s.lam • A.reduceFiltration p.1 G) ≤ 3 * s.ti 16

theorem IsRat.range_nonneg {y : A.M.F} {R D : ℝ} (h : IsRat d y R D) : 0 ≤ R :=
  (nrm_nonneg y).trans (h.range.nrm_le A.mass).1

theorem expect_dist_sq {K ι : Type} [Field K] [Infinite K] [Fintype ι] [Nonempty ι] {W : LeveledPartitionPartyModel K} (ν : ι → K)
    (ϑ : ℝ≥0) (r : ℕ) (g : ι → Ren) (z₀ : W.M.F) (σ : Fin (2 * r) → ι) :
    let ξ := loFib W.mass ν ϑ r (fun i => g i • z₀) σ
    (𝔼 i, dist (g i • z₀) (ξ (ν i)) ^ 2) =
      nrm z₀ ^ 2 - nrm (ξ 0) ^ 2 + 2 * (nrm (ξ 0) ^ 2 - 𝔼 i, ip (g i • z₀) (ξ (ν i))) := by
  intro ξ
  have term : ∀ i, dist (g i • z₀) (ξ (ν i)) ^ 2 = nrm z₀ ^ 2 + nrm (ξ 0) ^ 2 - 2 * ip (g i • z₀) (ξ (ν i)) :=
    fun i => by rw [dist_sq_eq, ← coneInner_self (g i • z₀), inner_smul_invariant, coneInner_self, loFib_nrm W.mass σ (ν i) 0]
  simp only [term, Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const]
  ring

theorem move_at (P : Nat.Primes) {m k : ℕ} (hk : 8 * k ≤ (P : ℕ)) (hm : 4 * (P : ℕ) ≤ m + 1) {g : ℕ → Ren}
    (hg : ∀ v v', g (v + v') = g v * g v') (z₀ : A.M.F) (ξ : ℚ → A.M.F) (ξ' : Kbar P → (A.res P).M.F)
    (c : Fin k → Kbar P) {δ : ℝ} (h : ∀ x : ℕ, (∀ v, (x : Kbar P) ≠ c v) → dist (A.reduceFiltration P (ξ x)) (ξ' x) ≤ δ) :
    dist (g P • A.reduceFiltration P z₀) (A.reduceFiltration P z₀) ≤
      3 * √(𝔼 i : Fin (m + 1), dist (g (i + 1) • z₀) (ξ (succNode ℚ i)) ^ 2) + 2 * δ := by
  obtain ⟨i, i', off, e, sum⟩ := exists_pair_off (K := Kbar P) P P.2.pos hk hm c
    fun i => dist (g (i + 1) • z₀) (ξ (succNode ℚ i))
  have same : (((i' : ℕ) + 1 : ℕ) : Kbar P) = (((i : ℕ) + 1 : ℕ) : Kbar P) := by
    rw [e, add_right_comm, Nat.cast_add _ (P : ℕ), CharP.cast_eq_zero (Kbar P) P, add_zero]
  have h₁ : dist (A.reduceFiltration P (ξ (succNode ℚ i))) (ξ' _) ≤ δ := h _ off
  have h₂ : dist (A.reduceFiltration P (ξ (succNode ℚ i'))) (ξ' _) ≤ δ := h _ (same ▸ off)
  have d₁ := lipschitz_dist_reduction_le P (ξ (succNode ℚ i)) (g (i + 1) • z₀)
  have d₂ := lipschitz_dist_reduction_le P (g (i' + 1) • z₀) (ξ (succNode ℚ i'))
  have shift : dist (g (i' + 1) • A.reduceFiltration P z₀) (g (i + 1) • A.reduceFiltration P z₀) = dist (g P • A.reduceFiltration P z₀) (A.reduceFiltration P z₀) := by
    rw [e, add_right_comm, hg, mul_smul, _root_.dist_smul]
  rw [same] at h₂
  rw [reduction_smul, dist_comm (ξ _)] at d₁
  rw [reduction_smul] at d₂
  have t₁ := dist_triangle4 (g (i' + 1) • A.reduceFiltration P z₀) (A.reduceFiltration P (ξ (succNode ℚ i'))) (ξ' ((i : ℕ) + 1 : ℕ))
    (g (i + 1) • A.reduceFiltration P z₀)
  have t₂ := dist_triangle_left (ξ' ((i : ℕ) + 1 : ℕ)) (g (i + 1) • A.reduceFiltration P z₀) (A.reduceFiltration P (ξ (succNode ℚ i)))
  linarith

end AbcFoundations.JetTheory.Step

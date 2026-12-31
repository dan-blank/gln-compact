import ForMathlib.Algebra.StarAlgebras.Matrices
import ForMathlib.Analysis.WeylIntegration.Cayley

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Real Nat ComplexConjugate

noncomputable section

namespace Science.WeylIntegration

variable {n : ℕ}

private theorem exists_unitary_perm (σ : Equiv.Perm (Fin n)) :
    ∃ P : unitaryGroup (Fin n) ℂ, ∀ d : Fin n → ℂ,
      (P : Mat n) * diagonal d * star (P : Mat n) = diagonal (d ∘ σ) := by
  have key : ∀ d : Fin n → ℂ, (1 : Mat n).submatrix σ id * diagonal d *
      star ((1 : Mat n).submatrix σ id) = diagonal (d ∘ σ) := by
    intro d
    ext i j
    simp [mul_apply, diagonal, one_apply, star_apply, apply_ite star]
    by_cases h : i = j
    · simp [h]
    · simp [h]
  refine ⟨⟨(1 : Mat n).submatrix σ id, ?_⟩, key⟩
  rw [mem_unitaryGroup_iff]
  have := key fun _ => 1
  rw [diagonal_one, mul_one] at this
  rw [this]
  exact diagonal_one

theorem exists_hermConj_perm (σ : Equiv.Perm (Fin n)) :
    ∃ P : unitaryGroup (Fin n) ℂ, ∀ x : Fin n → ℝ, hermConj P (hermDiag x) = hermDiag (x ∘ σ) := by
  obtain ⟨P, hP⟩ := exists_unitary_perm σ
  exact ⟨P, fun x => Subtype.ext (hP fun i => (x i : ℂ))⟩

theorem exists_perm_eigenvalues (H : Herm n) :
    ∃ σ : Equiv.Perm (Fin n), (Herm.isHermitian H).eigenvalues = hermEigenvalues H ∘ σ := by
  refine ⟨((Fintype.equivOfCardEq (Fintype.card_fin _)).symm).trans
    (finCongr (Fintype.card_fin n)), ?_⟩
  funext i
  rfl

theorem exists_hermConj_hermDiag (H : Herm n) :
    ∃ U : unitaryGroup (Fin n) ℂ, H = hermConj U (hermDiag (hermEigenvalues H)) := by
  obtain ⟨σ, hσ⟩ := exists_perm_eigenvalues H
  obtain ⟨P, hP⟩ := exists_hermConj_perm σ
  refine ⟨(Herm.isHermitian H).eigenvectorUnitary * P, ?_⟩
  rw [hermConj_mul, hP, ← hσ]
  exact Subtype.ext (Herm.isHermitian H).spectral_theorem

private theorem diagU_const_comm (c : Circle) (g : unitaryGroup (Fin n) ℂ) :
    diagU (fun _ => c) * g = g * diagU fun _ => c := by
  apply Subtype.ext
  ext i j
  change (diagonal (fun _ => (c : ℂ)) * (g : Mat n) : Mat n) i j =
    ((g : Mat n) * diagonal (fun _ => (c : ℂ)) : Mat n) i j
  rw [mul_diagonal, diagonal_mul, mul_comm]

private theorem exists_circle_det_ne_zero (A : Mat n) :
    ∃ c : Circle, (1 + diagonal (fun _ => (c : ℂ)) * A).det ≠ 0 := by
  classical
  have hinf : (Set.range (fun w : Circle => (w : ℂ))).Infinite := by
    have h1 : ((fun x : ℝ => (Circle.exp x : ℂ)) '' Set.Ioc 0 1).Infinite := by
      refine (Set.Ioc_infinite (zero_lt_one' ℝ)).image ?_
      intro x hx y hy h
      exact Circle.exp_injOn_Ioc (a := 0) (b := 1) (by linarith [Real.pi_gt_three]) hx hy
        (Subtype.ext h)
    refine h1.mono ?_
    rintro _ ⟨x, -, rfl⟩
    exact ⟨_, rfl⟩
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hinf.exists_notMem_finset A.charpoly.roots.toFinset
  rw [Multiset.mem_toFinset, Polynomial.mem_roots A.charpoly_monic.ne_zero, Polynomial.IsRoot,
    eval_charpoly] at hw
  refine ⟨-w⁻¹, fun h => hw ?_⟩
  have : scalar (Fin n) (w : ℂ) - A =
      diagonal (fun _ => (w : ℂ)) * (1 + diagonal (fun _ => ((-w⁻¹ : Circle) : ℂ)) * A) := by
    rw [mul_add, mul_one, ← mul_assoc, diagonal_mul_diagonal]
    ext i j
    simp [sub_eq_add_neg, diagonal_mul]
  change (scalar (Fin n) (w : ℂ) - A).det = 0
  rw [this, det_mul, h, mul_zero]

theorem exists_conj_diagU (U : unitaryGroup (Fin n) ℂ) :
    ∃ (g : unitaryGroup (Fin n) ℂ) (z : Fin n → Circle), U = g * diagU z * g⁻¹ := by
  obtain ⟨c, hc⟩ := exists_circle_det_ne_zero (U : Mat n)
  obtain ⟨H, hH⟩ := (mem_range_cayley (diagU (fun _ => c) * U)).2 hc
  obtain ⟨g, hg⟩ := exists_hermConj_hermDiag H
  rw [hg, cayley_hermConj, cayley_hermDiag] at hH
  refine ⟨g, (fun _ => c⁻¹) * fun i => Circle.exp (2 * Real.arctan (hermEigenvalues H i)), ?_⟩
  rw [diagU_mul, ← mul_assoc, ← diagU_const_comm, mul_assoc, mul_assoc, ← mul_assoc g, hH,
    ← mul_assoc, ← diagU_mul]
  have : diagU ((fun _ => c⁻¹) * fun _ => c : Fin n → Circle) = 1 := by
    apply Subtype.ext
    change diagonal _ = (1 : Mat n)
    simp
  rw [this, one_mul]

end Science.WeylIntegration

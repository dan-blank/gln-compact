import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageStatements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Analytic.LogarithmBound
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.AbelianCoordinates
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.HomomorphismExtensionTrace
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.BasisExpansion

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFirstCase
open Filter Topology ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.C Matrix
variable {p : ℕ} [Fact p.Prime]
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem exists_one_add_prime_sq_smul_pow_eq (B : Matrix ι ι ℤ_[p]) (n : ℕ) : ∃ C : Matrix ι ι ℤ_[p], (1 + (p : ℤ_[p]) ^ 2 • B) ^ n = 1 + (p : ℤ_[p]) ^ 2 • C := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n h =>
    obtain ⟨C, h⟩ := h
    refine ⟨C + B + (p : ℤ_[p]) ^ 2 • (C * B), ?_⟩
    rw [pow_succ, h]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm]
    abel
theorem torsion_one_add_sq_smul_eq_one_of_pow_eq_one (k : ℕ) : ∀ B : Matrix ι ι ℤ_[p], (1 + (p : ℤ_[p]) ^ 2 • B) ^ p ^ k = 1 → 1 + (p : ℤ_[p]) ^ 2 • B = 1 := by
  induction k with
  | zero => intro B h; simpa using h
  | succ k ih =>
    intro B h
    obtain ⟨C, c⟩ := exists_one_add_prime_sq_smul_pow_eq B p
    rw [pow_succ' p, pow_mul, c] at h
    rw [ih C h] at c
    choose D d using exists_one_add_prime_sq_smul_pow_eq B
    have s := mul_geom_sum (1 + (p : ℤ_[p]) ^ 2 • B) p
    have e : ∑ i ∈ Finset.range p, (1 + (p : ℤ_[p]) ^ 2 • B) ^ i = (p : ℤ_[p]) • (1 + (p : ℤ_[p]) • ∑ i ∈ Finset.range p, D i) := by
      simp only [d, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_add, smul_smul, ← Finset.smul_sum, ← sq, ← Nat.cast_smul_eq_nsmul ℤ_[p]]
    set M := 1 + (p : ℤ_[p]) • ∑ i ∈ Finset.range p, D i with hM
    have n : M.det ≠ 0 := fun z => by
      have := congrArg PadicInt.toZMod z
      rw [RingHom.map_det, map_zero, hM, map_add, map_one, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul, add_zero, det_one] at this
      exact one_ne_zero this
    rw [c, e, sub_self] at s
    have t := congrArg (· * M.adjugate) s
    simp only [zero_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_adjugate, mul_one, smul_smul] at t
    exact sub_eq_zero.1 ((smul_eq_zero.1 t).resolve_left (mul_ne_zero (by exact_mod_cast (Fact.out : p.Prime).ne_zero) n))
theorem eventually_eq_one_of_pow_prime_pow_eq_one : ∀ᶠ A : Matrix ι ι ℚ_[p] in 𝓝 1, ∀ k, A ^ p ^ k = 1 → A = 1 := by
  have hp : (p : ℚ_[p]) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have : ∀ᶠ A : Matrix ι ι ℚ_[p] in 𝓝 1, ∀ i j, ‖(A - 1) i j / (p : ℚ_[p]) ^ 2‖ < 1 := eventually_all.2 fun i => eventually_all.2 fun j =>
    (Continuous.tendsto' (f := fun A : Matrix ι ι ℚ_[p] => ‖(A - 1) i j / (p : ℚ_[p]) ^ 2‖) (by fun_prop) 1 0 (by simp)).eventually_lt_const one_pos
  refine this.mono fun A h k e => ?_
  let B : Matrix ι ι ℤ_[p] := of fun i j => ⟨_, (h i j).le⟩
  let f := (PadicInt.Coe.ringHom (p := p)).mapMatrix (m := ι)
  have i : Function.Injective f := Matrix.map_injective Subtype.val_injective
  have a : f (1 + (p : ℤ_[p]) ^ 2 • B) = A := by
    rw [map_add, map_one, ← eq_sub_iff_add_eq']
    ext i j
    change (((p : ℤ_[p]) ^ 2 * B i j : ℤ_[p]) : ℚ_[p]) = _
    push_cast
    exact mul_div_cancel₀ _ hp
  rw [← a, torsion_one_add_sq_smul_eq_one_of_pow_eq_one k B (i (by rw [map_pow, a, e, map_one])), map_one]
end
variable {X : Fr p}
end ProPGrothendieck.OpenSubgroupCriterionFirstCase

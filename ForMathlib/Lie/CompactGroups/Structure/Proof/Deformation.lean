import ForMathlib.Lie.CompactGroups.Structure.Proof.Defs
import Mathlib

open Filter Topology
open scoped RealInnerProductSpace

namespace Science.CompactGroups

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]

omit [FiniteDimensional ℝ L] in
private theorem sum_adj {M : Type*} [AddCommGroup M] [Module ℝ M] {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ L)
    (B : L →ₗ[ℝ] L →ₗ[ℝ] M) {S T : L → L} (h : ∀ x y, ⟪S x, y⟫ = ⟪x, T y⟫) :
    ∑ i, B (S (b i)) (b i) = ∑ i, B (b i) (T (b i)) := by
  have e1 (i) : B (S (b i)) (b i) = ∑ j, ⟪b j, S (b i)⟫ • B (b j) (b i) := by
    conv_lhs => rw [← b.sum_repr' (S (b i))]
    simp
  have e2 (i) : B (b i) (T (b i)) = ∑ j, ⟪b j, T (b i)⟫ • B (b i) (b j) := by
    conv_lhs => rw [← b.sum_repr' (T (b i))]
    simp
  simp only [e1, e2]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [real_inner_comm, h]

variable {br : L →L[ℝ] L →L[ℝ] L} {P : L →L[ℝ] L}

theorem IsCenterlessProjection.eq_zero (hb : IsInvariantBracket br) (h : IsCenterlessProjection br P) {D : L →L[ℝ] L}
    (sym : ∀ x y, ⟪D x, y⟫ = ⟪x, D y⟫) (off : ∀ x, D x = P (D x) + D (P x))
    (der : ∀ x y, D (br (P x) (P y)) = br (D (P x)) (P y) + br (P x) (D (P y)))
    (crit : ∀ n, ∑ i, ⟪D (stdOrthonormalBasis ℝ L i), br n (P (stdOrthonormalBasis ℝ L i)) -
      P (br n (stdOrthonormalBasis ℝ L i))⟫ = 0) : D = 0 := by
  set b := stdOrthonormalBasis ℝ L
  have c1 : ∑ i, br (P (b i)) (D (b i)) = 0 := by
    generalize hn : ∑ i, br (P (b i)) (D (b i)) = n
    have a := crit n
    have e := sum_adj b ((innerₗ L).compl₂ ((br n : L →ₗ[ℝ] L) ∘ₗ (P : L →ₗ[ℝ] L))) sym
    simp only [LinearMap.compl₂_apply, innerₗ_apply_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe] at e
    have e' : ∑ i, ⟪D (b i), P (br n (b i))⟫ = -∑ i, ⟪D (b i), br n (P (b i))⟫ := by
      rw [e, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← h.symm, real_inner_comm, hb.skew]
    simp only [inner_sub_right, Finset.sum_sub_distrib, e'] at a
    have a' : ∑ i, ⟪D (b i), br n (P (b i))⟫ = 0 := by linarith
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← a']
    conv_lhs => enter [3]; rw [← hn]
    rw [inner_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [real_inner_comm (br n _), hb.anti n, inner_neg_left, hb.skew, neg_neg]
  let B : L →ₗ[ℝ] L →ₗ[ℝ] L := (br.toLinearMap₁₂).compl₁₂ (P : L →ₗ[ℝ] L) (D : L →ₗ[ℝ] L)
  have hB (u v) : B u v = br (P u) (D v) := rfl
  have c2 : ∑ i, br (P (b i)) (D (P (b i))) = 0 := by
    have := sum_adj b B h.symm
    simp only [hB, h.idem] at this
    rw [← this, c1]
  have c3 (y x : L) : br (P x) (D (P y)) = 0 := by
    have s := sum_adj b (B.compl₂ (P : L →ₗ[ℝ] L)) (S := fun x => br (P y) (P x)) (T := fun x => -br (P y) (P x))
      fun u v => by rw [← h.closed, h.symm, hb.skew, inner_neg_right, h.symm, h.closed]
    simp only [LinearMap.compl₂_apply, hB, ContinuousLinearMap.coe_coe, h.closed, map_neg, Finset.sum_neg_distrib] at s
    have t := congrArg (br (P y)) c2
    simp only [map_sum, map_zero, hb.jacobi (P y), Finset.sum_add_distrib, s] at t
    have u : ∑ i, br (P (b i)) (br (D (P y)) (P (b i))) = 0 := by
      simp only [der, map_add, Finset.sum_add_distrib] at t
      rwa [neg_add_rev, add_right_comm, neg_add_cancel, zero_add, neg_eq_zero] at t
    have v : ∑ i, ‖br (P (b i)) (D (P y))‖ ^ 2 = 0 := by
      have := congrArg (fun z => ⟪z, D (P y)⟫) u
      simp only [sum_inner, inner_zero_left] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => by
        rw [hb.skew, hb.anti (D (P y)), inner_neg_left, neg_neg, real_inner_self_eq_norm_sq]
    have w (i) : br (P (b i)) (D (P y)) = 0 := by
      simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 v i (Finset.mem_univ i)
    rw [← b.sum_repr x]
    simp [w]
  have c4 (w : L) : P (D w) = 0 := h.center _ (h.idem _) fun y => by
    have k (z : L) : ⟪br (P (D w)) (P y), P z⟫ = 0 := by
      rw [hb.anti, inner_neg_left, hb.skew, neg_neg, h.symm, h.closed, sym, der, c3, hb.anti, c3]
      simp
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    conv_lhs => enter [3]; rw [← h.closed]
    exact k _
  ext1 x
  have c5 : D (P x) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), sym, h.symm, c4, inner_zero_right]
  rw [off, c4, c5, add_zero]
  rfl

end Science.CompactGroups

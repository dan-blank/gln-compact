import AnabelianGeometry.AbsoluteGrothendieckConjecture.RootClusterSplitting.Decomposition

open Polynomial

namespace AbsoluteGrothendieck

noncomputable section

variable {K B : Type*} [NontriviallyNormedField K] [NormedAddCommGroup B] [NormedSpace K B]

theorem sum_mul_sum_orthogonal_idempotents {n : ℕ} {f : Fin n → B →L[K] B} (hi : ∀ i, IsIdempotentElem (f i))
    (ho : ∀ i j, i ≠ j → f i * f j = 0) (S T : Finset (Fin n)) :
    (∑ i ∈ S, f i) * (∑ j ∈ T, f j) = ∑ i ∈ S ∩ T, f i := by
  rw [Finset.sum_mul, ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  by_cases hiT : i ∈ T
  · rw [if_pos hiT, Finset.sum_eq_single_of_mem i hiT (fun j _ hj => ho i j (Ne.symm hj)),
      (hi i).eq]
  · rw [if_neg hiT]
    exact Finset.sum_eq_zero fun j hj => ho i j (fun h => hiT (by rw [h]; exact hj))

theorem isClosed_range_of_isIdempotentElem {g : B →L[K] B} (hg : IsIdempotentElem g) :
    IsClosed (LinearMap.range (g : B →ₗ[K] B) : Set B) := by
  have key : (LinearMap.range (g : B →ₗ[K] B) : Set B) = {v | g v = v} := by
    ext v
    simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      Set.mem_setOf_eq]
    constructor
    · rintro ⟨w, rfl⟩
      change (g * g) w = g w
      rw [hg.eq]
    · intro hv
      exact ⟨v, hv⟩
  rw [key]
  exact isClosed_eq g.continuous continuous_id

section main

variable [IsUltrametricDist K] [IsAlgClosed K] [IsUltrametricDist B] [CompleteSpace B]

theorem exists_idempotentClusterDecomposition_one {U V : B →L[K] B} {P : K[X]} {c : K} (h : approxPolynomialRelation U V P c) :
    ∃ (n : ℕ) (f : Fin n → B →L[K] B) (b : Fin n → K),
      isIdempotentClusterDecomposition U 1 P ‖c‖ (normRootRadius c P.natDegree) n f b := by
  obtain ⟨hU, hV, -, hP, hroots, hc, hPU⟩ := h
  have hgr : hasPowerGrowthLe (aeval U P * 1) ‖c‖ := by
    rw [mul_one, hPU]
    simpa using hasPowerGrowthLe_smul c (hasPowerGrowthLe_of_norm_le hV)
  rcases Nat.eq_zero_or_pos P.natDegree with hm | hm
  · have h1 : aeval U P = 1 := by rw [eq_one_of_monic_natDegree_zero hP hm, map_one]
    have hn : ‖(1 : B →L[K] B)‖ < 1 := by
      rw [← h1, hPU, norm_smul]
      calc ‖c‖ * ‖V‖ ≤ ‖c‖ * 1 := mul_le_mul_of_nonneg_left hV (norm_nonneg _)
        _ < 1 := by rwa [mul_one]
    have hB : ∀ x : B, x = 0 := by
      intro x
      have hx : ‖x‖ ≤ ‖(1 : B →L[K] B)‖ * ‖x‖ := by
        simpa using (1 : B →L[K] B).le_opNorm x
      have h0 : ‖x‖ ≤ 0 := by nlinarith [norm_nonneg x, norm_nonneg (1 : B →L[K] B)]
      exact norm_le_zero_iff.mp h0
    have h10 : (0 : B →L[K] B) = 1 :=
      ContinuousLinearMap.ext fun x => (hB _).trans (hB _).symm
    refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun _ i => i.elim0⟩
    simpa using h10
  · exact exists_idempotentClusterDecomposition_piece P.natDegree U 1 P hU IsIdempotentElem.one (Commute.one_right U) hP rfl hm
      hroots ‖c‖ (norm_nonneg c) hgr

end main

end

end AbsoluteGrothendieck

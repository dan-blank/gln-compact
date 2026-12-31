import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.ValueAtZero

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.E MvPowerSeries Matrix

theorem pj2_alg {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (P L : Matrix n n K) (hPP : P * P = P) (hL : IsUnit L.det) (h : (1 - P) * L = L * Pᵀ) :
    P.rank * 2 = Fintype.card n := by
  have e1 : (1 - P).rank = P.rank := by
    rw [← rank_mul_eq_left_of_isUnit_det L (1 - P) hL, h,
      rank_mul_eq_right_of_isUnit_det L Pᵀ hL, rank_transpose]
  have hk : LinearMap.range (Matrix.toLin' (1 - P)) = LinearMap.ker (Matrix.toLin' P) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
        mul_sub, mul_one, hPP, sub_self, Matrix.zero_mulVec]
    · intro v hv
      rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv
      refine ⟨v, ?_⟩
      rw [Matrix.toLin'_apply, Matrix.sub_mulVec, hv, Matrix.one_mulVec, sub_zero]
  have e2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' P)
  have h1 : Module.finrank K (LinearMap.range (Matrix.toLin' P)) = P.rank := rfl
  have h2 : Module.finrank K (LinearMap.range (Matrix.toLin' (1 - P))) = (1 - P).rank := rfl
  rw [hk] at h2
  rw [Module.finrank_fintype_fun_eq_card] at e2
  omega

theorem pj2_monoDet {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (s : n → K) (hs : ∀ i, s i ≠ 0) (π : Equiv.Perm n) :
    IsUnit (Matrix.of fun k j => if j = π k then s k else 0 : Matrix n n K).det := by
  apply Matrix.isUnit_det_of_right_inverse (B := Matrix.of fun j m => if j = π m then (s m)⁻¹ else 0)
  ext k m
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (π k)]
  · by_cases hkm : k = m
    · subst hkm; simp [hs k]
    · have : π k ≠ π m := fun h => hkm (π.injective h)
      simp [hkm, this]
  · intro j _ hj; simp [hj]
  · simp

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem pj2_coeffMul {h : ℕ} (F G : MvPowerSeries (Fin h) ℂ_[p]) (i : Fin h) :
    coeff (Finsupp.single i 1) (F * G) =
      coeff 0 F * coeff (Finsupp.single i 1) G + coeff (Finsupp.single i 1) F * coeff 0 G := by
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ]

theorem pj2_L0 {h : ℕ} (a : Fin h) : coeff 0 (logOneAddXPadicComplex p a) = 0 := by
  show (if (0 : Fin h →₀ ℕ) = Finsupp.single a ((0 : Fin h →₀ ℕ) a) ∧ 0 < (0 : Fin h →₀ ℕ) a then
    (-1 : ℂ_[p]) ^ ((0 : Fin h →₀ ℕ) a + 1) / (((0 : Fin h →₀ ℕ) a : ℕ) : ℂ_[p]) else 0) = 0
  simp

theorem pj2_L1 {h : ℕ} (a i : Fin h) :
    coeff (Finsupp.single i 1) (logOneAddXPadicComplex p a) = if a = i then 1 else 0 := by
  show (if Finsupp.single i 1 = Finsupp.single a ((Finsupp.single i 1 : Fin h →₀ ℕ) a) ∧
      0 < (Finsupp.single i 1 : Fin h →₀ ℕ) a then
    (-1 : ℂ_[p]) ^ ((Finsupp.single i 1 : Fin h →₀ ℕ) a + 1) /
      (((Finsupp.single i 1 : Fin h →₀ ℕ) a : ℕ) : ℂ_[p]) else 0) = _
  by_cases hai : a = i
  · subst hai; simp
  · have : (Finsupp.single i 1 : Fin h →₀ ℕ) a = 0 := by
      rw [Finsupp.single_apply]; simp [Ne.symm hai]
    simp [this, hai]

theorem pj2_E1 {h : ℕ} (P : Matrix (Fin h) (Fin h) ℂ_[p]) (f : MvPowerSeries (Fin h) ℂ_[p])
    (i : Fin h) :
    coeff (Finsupp.single i 1) (logDerivation p P f) = ∑ j, P i j * coeff (Finsupp.single j 1) f := by
  unfold logDerivation
  simp only [map_sum, map_smul, smul_eq_mul, pj2_coeffMul, pj2_L0, pj2_L1,
    coeff_zero_invariantDerivation, zero_mul, zero_add, ite_mul, one_mul]
  simp [Finset.sum_ite_eq']

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core

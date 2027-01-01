import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ProcyclicStabiliser.IndexLowerBound
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.LevelMatrices.BlockCompatibility


namespace AbsoluteGrothendieck.LevelTower.Ee
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl AbsoluteGrothendieck.LevelTower.Cn
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem hom_pow_eq_natCast_mul_atEveryPrime {U : Subgroup X.F} {φ : U → ℂ_[p]} (h : isContinuousHomToCp p U φ) (u : U) : ∀ m : ℕ, φ (u ^ m) = m * φ u
  | 0 => by
    have := h.2 1 1
    rw [mul_one] at this
    rw [pow_zero, Nat.cast_zero, zero_mul]
    linear_combination -this
  | m + 1 => by
    rw [pow_succ, h.2, hom_pow_eq_natCast_mul_atEveryPrime h u m]
    push_cast
    ring

theorem weight_one_form_divisible_prime_pow_atEveryPrime (M : L0.ModAtEveryPrime X) (hM : M.IsFull) {U : Subgroup X.F} (hU : M.V ≤ U) {φ : U → ℂ_[p]}
    (h : φ ∈ HomsOfWeight₂ p X.ρ U 1) (k : ℕ) (v : U) (hv : (v : X.F) ∈ M.V) (hk : ∀ i, (p : ℤ_[p]) ^ k ∣ M.ab v i) :
    ∃ w : U, φ v = (p : ℂ_[p]) ^ k * φ w := by
  have h1 := AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences.restrict_mem_Hw₃ p X.ρ hU h
  obtain ⟨c, hc⟩ := HodgeTateAction.ht_factor M.ex.1 (genusZero_isHom_ab_coord_atEveryPrime M) (genusZero_exists_mem_ab_eq_atEveryPrime M) h1.choose_spec.2.2.1 fun v hv => (hM v).1 hv _ h1
  choose b hb using hk
  obtain ⟨w, hw, e⟩ := genusZero_exists_mem_ab_eq_atEveryPrime M b
  refine ⟨⟨w, hU hw⟩, (hc ⟨v, hv⟩).trans (Eq.trans ?_ (congrArg (_ * ·) (hc ⟨w, hw⟩).symm))⟩
  simp only [hb, e, map_mul, map_pow, map_natCast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end

end AbsoluteGrothendieck.LevelTower.Ee

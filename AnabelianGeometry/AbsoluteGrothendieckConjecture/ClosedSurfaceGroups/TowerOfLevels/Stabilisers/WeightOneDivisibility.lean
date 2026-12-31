import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.Notation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.TowerStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.WeightBases
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Stabilisers.StabiliserNeighbourhood
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Chains.FormDetection

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Ee
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Dc AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Nl AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Cn
variable {X : Ctx p} {A : Arith X.toBase}

theorem hom_apply_pow_eq_mul {U : Subgroup X.F} {φ : U → ℂ_[p]} (h : isContinuousHomToCp p U φ) (u : U) : ∀ m : ℕ, φ (u ^ m) = m * φ u
  | 0 => by
    have := h.2 1 1
    rw [mul_one] at this
    rw [pow_zero, Nat.cast_zero, zero_mul]
    linear_combination -this
  | m + 1 => by
    rw [pow_succ, h.2, hom_apply_pow_eq_mul h u m]
    push_cast
    ring

theorem exists_eq_prime_pow_mul_of_weight_one (M : L0.Mod X) (hM : M.IsFull) {U : Subgroup X.F} (hU : M.V ≤ U) {φ : U → ℂ_[p]}
    (h : φ ∈ HomsOfWeight₂ p X.ρ U 1) (k : ℕ) (v : U) (hv : (v : X.F) ∈ M.V) (hk : ∀ i, (p : ℤ_[p]) ^ k ∣ M.ab v i) :
    ∃ w : U, φ v = (p : ℂ_[p]) ^ k * φ w := by
  have h1 := AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences.restrict_mem_Hw₃ p X.ρ hU h
  obtain ⟨c, hc⟩ := HodgeTateAction.ht_factor (exists_pair_foxDerivationMatrix M).1 (isHom_mod_ab_apply M) (exists_ab_eq_lattice_element M) h1.choose_spec.2.2.1 fun v hv => (hM v).1 hv _ h1
  choose b hb using hk
  obtain ⟨w, hw, e⟩ := exists_ab_eq_lattice_element M b
  refine ⟨⟨w, hU hw⟩, (hc ⟨v, hv⟩).trans (Eq.trans ?_ (congrArg (_ * ·) (hc ⟨w, hw⟩).symm))⟩
  simp only [hb, e, map_mul, map_pow, map_natCast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Ee
end

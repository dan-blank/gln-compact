import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ClassesOfZeros.CoordinatesAtZero
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.PointsAgree

namespace AbsoluteGrothendieck.W82.G3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {K K' : Type} [Field K] [Field K'] [Algebra (Qb p) K] [Algebra (Qb p) K']

theorem valuation_lt_iff_valuation_div_lt_one (O : ValuationSubring K) (a b : K) : O.valuation a < O.valuation b ↔ b ≠ 0 ∧ O.valuation (a / b) < 1 := by
  by_cases hb : b = 0
  · simp [hb]
  · rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hb))]
    simp [hb]

theorem place_valuation_const_mul_le (O : Place (Qb p) K) (c : Qb p) (a : K) : O.1.valuation (algebraMap (Qb p) K c * a) ≤ O.1.valuation a := by
  rw [map_mul]
  exact mul_le_of_le_one_left' ((O.1.valuation_le_one_iff _).mpr (O.2.1 c))

theorem place_valuation_const_mul (O : Place (Qb p) K) {c : Qb p} (hc : c ≠ 0) (a : K) :
    O.1.valuation (algebraMap (Qb p) K c * a) = O.1.valuation a := by
  refine le_antisymm (place_valuation_const_mul_le O c a) ?_
  have := place_valuation_const_mul_le O c⁻¹ (algebraMap (Qb p) K c * a)
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at this

theorem place_valuation_prime_pow_mul (O : Place (Qb p) K) (k : ℕ) (a : K) : O.1.valuation ((p : K) ^ k * a) = O.1.valuation a := by
  have := place_valuation_const_mul O (pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : Qb p) ≠ 0)) a
  rwa [map_pow, map_natCast] at this

theorem exists_place_valuation_map_lt_iff (φ : K ≃+* K') (hφ : ∀ s : Qb p, φ (algebraMap (Qb p) K s) = algebraMap (Qb p) K' s)
    (O : Place (Qb p) K) : ∃ O' : Place (Qb p) K', (∀ a, φ a ∈ O'.1 ↔ a ∈ O.1) ∧
      (∀ a, O'.1.valuation (φ a) < 1 ↔ O.1.valuation a < 1) ∧
      ∀ a b, O'.1.valuation (φ a) < O'.1.valuation (φ b) ↔ O.1.valuation a < O.1.valuation b := by
  have h1 : ∀ a, φ a ∈ O.1.comap φ.symm.toRingHom ↔ a ∈ O.1 := fun a => by simp [ValuationSubring.mem_comap]
  have h2 : ∀ a, (O.1.comap φ.symm.toRingHom).valuation (φ a) < 1 ↔ O.1.valuation a < 1 := fun a => by
    rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₅, valuation_lt_one_iff_eq_zero_or_inv_notMem₅, ← map_inv₀, h1, map_eq_zero]
  refine ⟨⟨O.1.comap φ.symm.toRingHom, fun c => hφ c ▸ (h1 _).mpr (O.2.1 c), fun e => O.2.2 ?_⟩, h1, h2,
    fun a b => by rw [valuation_lt_iff_valuation_div_lt_one, valuation_lt_iff_valuation_div_lt_one, ← map_div₀, h2, map_ne_zero]⟩
  exact eq_top_iff.mpr fun a _ => (h1 a).mp (e ▸ trivial)
end

variable {X : Ctx p} {A : Arith X} {M M' : Mod X}

end
end AbsoluteGrothendieck.W82.G3

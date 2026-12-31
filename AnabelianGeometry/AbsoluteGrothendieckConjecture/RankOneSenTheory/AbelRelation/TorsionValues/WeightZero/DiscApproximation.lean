import AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.Logarithm
import AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.Cocycles
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.DenseSolutions

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem norm_eq_one_of_mem_principal_disc {x : ℂ_[p]} (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹) : ‖x‖ = 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h : ‖x - 1‖ < ‖(1 : ℂ_[p])‖ := by
    rw [norm_one]; exact hx.trans_lt (inv_lt_one_of_one_lt₀ hp1)
  have e : x = 1 + (x - 1) := by ring
  rw [e, padicComplex_norm_add_eq_of_lt h, norm_one]

theorem ne_zero_of_mem_principal_disc {x : ℂ_[p]} (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹) : x ≠ 0 := by
  intro h; have := norm_eq_one_of_mem_principal_disc hx; rw [h, norm_zero] at this; exact zero_ne_one this

theorem norm_mul_sub_one_le_inv_prime {x y : ℂ_[p]} (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹) (hy : ‖y - 1‖ ≤ (p : ℝ)⁻¹) :
    ‖x * y - 1‖ ≤ (p : ℝ)⁻¹ := by
  have e : x * y - 1 = (x - 1) * y + (y - 1) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hy)
  rw [norm_mul, norm_eq_one_of_mem_principal_disc hy, mul_one]; exact hx

theorem norm_inv_sub_one_le_inv_prime {x : ℂ_[p]} (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹) : ‖x⁻¹ - 1‖ ≤ (p : ℝ)⁻¹ := by
  have hx0 := ne_zero_of_mem_principal_disc hx
  have e : x⁻¹ - 1 = -(x⁻¹ * (x - 1)) := by field_simp; ring
  rw [e, norm_neg, norm_mul, norm_inv, norm_eq_one_of_mem_principal_disc hx, inv_one, one_mul]; exact hx

theorem padicLogLimit_one (hp : p ≠ 2) : padicLogLimit p 1 = 0 := by
  have h := norm_padicLogLimit_eq hp (1 : ℂ_[p]) (by rw [sub_self, norm_zero]; positivity)
  rw [sub_self, norm_zero] at h
  exact norm_eq_zero.1 h

theorem padicLogLimit_map (hp : p ≠ 2) (T : ℂ_[p] → ℂ_[p]) {x : ℂ_[p]} (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹)
    (hTx : ‖T x - 1‖ ≤ (p : ℝ)⁻¹) (hT : ContinuousAt T (padicLogLimit p x))
    (hseq : ∀ k, T (padicLogSeq x k) = padicLogSeq (T x) k) :
    T (padicLogLimit p x) = padicLogLimit p (T x) := by
  have h1 := (hT.tendsto).comp (tendsto_padicLogSeq hp x hx)
  have h2 := tendsto_padicLogSeq hp (T x) hTx
  refine tendsto_nhds_unique ?_ h2
  refine h1.congr fun k => ?_
  exact hseq k

theorem padicLogLimit_smul (hp : p ≠ 2) (σ : padicInertiaSubgroup p) {x : ℂ_[p]} (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹) :
    σ • padicLogLimit p x = padicLogLimit p (σ • x) := by
  refine padicLogLimit_map hp (fun z => σ • z) hx ?_ ((galoisExtendCompletion_continuous (σ : padicAbsGaloisGroup p)).continuousAt)
    fun k => ?_
  · rw [← inertia_smul_one_padicComplex σ, ← inertia_smul_sub_padicComplex, norm_inertia_smul_padicComplex]; exact hx
  · simp only [padicLogSeq]
    rw [inertia_smul_mul_padicComplex, AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.bd_smul_inv, inertia_smul_pow_padicComplex, inertia_smul_natCast_padicComplex,
      inertia_smul_sub_padicComplex, inertia_smul_pow_padicComplex, inertia_smul_one_padicComplex]

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

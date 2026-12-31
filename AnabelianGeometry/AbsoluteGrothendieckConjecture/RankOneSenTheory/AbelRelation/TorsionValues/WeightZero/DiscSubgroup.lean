import AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.DiscApproximation

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology Polynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def discSubgroup (H' : Subgroup (padicInertiaSubgroup p)) (c : padicInertiaSubgroup p → ℂ_[p])
    (hmul : ∀ σ ∈ H', ∀ τ ∈ H', c (σ * τ) = c σ * c τ) (h1 : c 1 = 1) : Subgroup (padicInertiaSubgroup p) where
  carrier := {σ | σ ∈ H' ∧ ‖c σ - 1‖ ≤ (p : ℝ)⁻¹}
  mul_mem' := by
    rintro σ τ ⟨hσ, h⟩ ⟨hτ, h'⟩
    exact ⟨H'.mul_mem hσ hτ, by rw [hmul _ hσ _ hτ]; exact norm_mul_sub_one_le_inv_prime h h'⟩
  one_mem' := ⟨H'.one_mem, by rw [h1, sub_self, norm_zero]; positivity⟩
  inv_mem' := by
    rintro σ ⟨hσ, h⟩
    refine ⟨H'.inv_mem hσ, ?_⟩
    have e : c σ⁻¹ = (c σ)⁻¹ := by
      have := hmul σ hσ σ⁻¹ (H'.inv_mem hσ)
      rw [mul_inv_cancel, h1] at this
      exact (inv_eq_of_mul_eq_one_right this.symm).symm
    rw [e]; exact norm_inv_sub_one_le_inv_prime h

theorem discSubgroup_open (H' : Subgroup (padicInertiaSubgroup p)) (hH' : IsOpen (H' : Set (padicInertiaSubgroup p)))
    (c : padicInertiaSubgroup p → ℂ_[p]) (hmul : ∀ σ ∈ H', ∀ τ ∈ H', c (σ * τ) = c σ * c τ) (h1 : c 1 = 1)
    (hc : ContinuousOn c H') : IsOpen (discSubgroup H' c hmul h1 : Set (padicInertiaSubgroup p)) := by
  have hb : IsOpen (Metric.closedBall (1 : ℂ_[p]) (p : ℝ)⁻¹) :=
    IsUltrametricDist.isOpen_closedBall _
      (inv_ne_zero (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  have h := hc.isOpen_inter_preimage hH' hb
  convert h using 1
  ext σ
  simp only [Set.mem_inter_iff, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
  rfl

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

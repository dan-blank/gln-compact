import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def continuousHomSubmodule {F : Type} [Group F] [TopologicalSpace F] (U : Subgroup F) :
    Submodule ℂ_[p] (U → ℂ_[p]) where
  carrier := {f | isContinuousHomToCp p U f}
  add_mem' := by
    rintro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    refine ⟨hf1.add hg1, fun u v => ?_⟩
    simp only [Pi.add_apply, hf2, hg2]
    ring
  zero_mem' := ⟨continuous_const, fun u v => by simp⟩
  smul_mem' := by
    rintro c f ⟨hf1, hf2⟩
    refine ⟨continuous_const.mul hf1, fun u v => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hf2]
    ring

variable {p}

theorem map_one_eq_zero_of_map_mul_eq_add₂ {G : Type*} [Group G] {f : G → ℂ_[p]}
    (hf : ∀ u v, f (u * v) = f u + f v) : f 1 = 0 := by
  have h := hf 1 1
  rw [mul_one] at h
  linear_combination -h

theorem map_inv_eq_neg_of_map_mul_eq_add {G : Type*} [Group G] {f : G → ℂ_[p]}
    (hf : ∀ u v, f (u * v) = f u + f v) (u : G) : f u⁻¹ = -f u := by
  have h := hf u u⁻¹
  rw [mul_inv_cancel, map_one_eq_zero_of_map_mul_eq_add₂ hf] at h
  linear_combination -h

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights

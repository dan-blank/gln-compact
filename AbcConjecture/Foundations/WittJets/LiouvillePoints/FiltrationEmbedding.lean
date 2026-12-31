module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.Defs
public import AbcConjecture.Foundations.Preliminaries.Filtrations.StepAdditivity
import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity
import AbcConjecture.Foundations.Heights.TameOperations.RoundingAndShifts
import AbcConjecture.Foundations.Heights.TameOperations.Scale

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AbcFoundations.Fil
open HCone
variable {L : Type*} [RkLat L] {T K : L} {x : Fil L} {c : ℝ}

theorem inner_ind_sub_le_mul_val_sub (h : K ≤ T) (hc : T ⊓ x.step c ≤ K) :
    ip (ind T) x - ip (ind K) x ≤ c * (val T - val K) := by
  have : Fact (K ≤ T) := ⟨h⟩
  have le : res K T x ≤ const c := fun a => by
    rcases le_or_gt a c with ha | ha
    · rw [const_step_of_le ha]; exact le_top
    · rw [const_step_of_lt ha]
      change x.step a ⊓ T ⊔ K ≤ K
      exact sup_le ((le_inf inf_le_right (inf_le_left.trans (x.anti ha.le))).trans hc) le_rfl
  have mean := mean_mono le
  rwa [mean_res, mean_const] at mean

theorem mul_val_sub_le_ip_ind_sub (h : K ≤ T) (hc : T ≤ x.step c) : c * (val T - val K) ≤ ip (ind T) x - ip (ind K) x := by
  have : Fact (K ≤ T) := ⟨h⟩
  have le : const c ≤ res K T x := fun a => by
    rcases le_or_gt a c with ha | ha
    · rw [const_step_of_le ha]
      change T ≤ x.step a ⊓ T ⊔ K
      exact le_sup_of_le_left (le_inf (hc.trans (x.anti ha)) le_rfl)
    · rw [const_step_of_lt ha]; exact bot_le
  have mean := mean_mono le
  rwa [mean_res, mean_const] at mean

theorem inf_step_le_box (x y : Fil L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) :=
  inf_le_box_step x y a b

end AbcFoundations.Fil

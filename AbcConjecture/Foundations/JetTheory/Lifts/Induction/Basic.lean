module

public import AbcConjecture.Foundations.JetTheory.Lifts.InductionStages
public import AbcConjecture.Foundations.JetTheory.Lifts.Induction.Sizes
import AbcConjecture.Foundations.Places.Words

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Chain
open HCone

variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ}

namespace Large
variable {s : Sc} (h : Large s)
include h
theorem lN : (s.lN : ℝ) = s.lam := Real.coe_toNNReal _ h.lam_pos.le
theorem rho (r : ℕ) : (s.rho r : ℝ) = s.t ^ r := Real.coe_toNNReal _ (pow_pos h.t_pos r).le
theorem eta_le : 0 < s.eta ∧ s.eta ≤ 1 := ⟨h.error_pos₂ 2, h.error_antitone (Nat.zero_le 2)⟩
theorem windowUpper_le_two_mul : (hiN s.eta s.lam : ℝ) ≤ 2 * s.lam := by
  have := h.eta_le
  have := h.lam_pos
  rw [hiN, hi, Real.coe_toNNReal _ (by nlinarith)]
  nlinarith
theorem wd_le : wd s.eta ≤ s.eta := by
  obtain ⟨h₀, h₁⟩ := h.eta_le
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end Large

def Small (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ s.t ^ 2
theorem ex_le (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
theorem one_le_ex (n j : ℕ) : 1 ≤ ex n j := by unfold ex; omega
theorem sz_mono {s : Sc} (h : 1 ≤ s.base n C₀) {k k' : ℕ} (hk : k ≤ k') : s.sz n C₀ k ≤ s.sz n C₀ k' :=
  Nat.add_le_add_right (Nat.pow_le_pow_right h hk) 2
section Cone
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X]
omit [Hadamard X] in
theorem nrm_le_add_dist (x y : X) : nrm x ≤ nrm y + dist x y := (dist_triangle x y 0).trans_eq (add_comm _ _)
theorem nrm_box_le (x y : X) : nrm (x ⊞₂ y) ≤ nrm x + nrm y := by simpa [nrm] using dist_box x y 0 0
variable [MulAction Ren X] [IsIsometricSMul Ren X] [SMulCommClass Ren ℝ≥0 X]
theorem fix_fixedProj {Γ : Type} (Z : NameSampleSpace → Γ) (u : X) : Fix Z (prZ Z u) := (proj_cone (cone_fix Z).1 (cone_fix Z).2 u).1
theorem fix_zero {Γ : Type} (Z : NameSampleSpace → Γ) : Fix Z (0 : X) := fun g _ => g_zero g
end Cone

variable (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include hA h₀
end AbcFoundations.JetTheory.Chain

import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.VaryingValuedLattices
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitLattices.DiagonalLimit
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationUltralimit.UniformTails

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
open Classical
namespace Gr
variable {𝒰 : Ultrafilter ℕ} {I : ℕ → Type} [∀ j, Fintype (I j)] [∀ j, Nonempty (I j)]

def complementProportion (s : Set (Σ j, I j)) (j : ℕ) : ℝ := ((Finset.univ.filter fun i : I j => (⟨j, i⟩ : Σ j, I j) ∉ s).card : ℝ) / card (I j)
omit [∀ j, Nonempty (I j)] in
theorem proportion_nonneg (s : Set (Σ j, I j)) (j) : 0 ≤ complementProportion s j := by unfold complementProportion; positivity
omit [∀ j, Nonempty (I j)] in
theorem complementProportion_anti {s t : Set (Σ j, I j)} {j} (h : ∀ i, (⟨j, i⟩ : Σ j, I j) ∈ s → (⟨j, i⟩ : Σ j, I j) ∈ t) : complementProportion t j ≤ complementProportion s j :=
  div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun a => hi (h i a))) (Nat.cast_nonneg _)
omit [∀ j, Nonempty (I j)] in
theorem complementProportion_inter_le (s t : Set (Σ j, I j)) (j) : complementProportion (s ∩ t) j ≤ complementProportion s j + complementProportion t j := by
  rw [complementProportion, complementProportion, complementProportion, ← add_div, ← Nat.cast_add]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (le_trans (Finset.card_le_card fun i hi => ?_)
    (Finset.card_union_le _ _))) (Nat.cast_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Set.mem_inter_iff] at hi ⊢
  tauto
def mo (𝒰 : Ultrafilter ℕ) (I : ℕ → Type) [∀ j, Fintype (I j)] : Filter (Σ j, I j) where
  sets := {s | Tendsto (complementProportion s) 𝒰 (𝓝 0)}
  univ_sets := tendsto_const_nhds.congr fun j => by simp [complementProportion]
  sets_of_superset h l := squeeze_zero (proportion_nonneg _) (fun _ => complementProportion_anti fun _ a => l a) h
  inter_sets {s t} h k := squeeze_zero (proportion_nonneg _) (complementProportion_inter_le s t) (by simpa using Tendsto.add h k)
variable {L : ∀ j, I j → Type} [∀ j i, RkLat (L j i)]
abbrev DependentFamilyLattice (L : ∀ j, I j → Type) (j : ℕ) := FamD (weightAux (I j)) (I j) (L j)
theorem filtration_clip_smul {L : Type} [RkLat L] (c a : ℝ≥0) (x : Fil L) : (c • x).clip (c * a) = c • x.clip a := by
  refine Fil.ext (funext fun s => ?_)
  rcases eq_or_ne c 0 with rfl | hc
  · rw [HCone.zero_smul, HCone.zero_smul, Fil.step_clip_eq_ite, Fil.zero_step]
    simp only [zero_mul, NNReal.coe_zero, neg_zero]
    split_ifs <;> rfl
  · have : (0 : ℝ) < c := by positivity
    rw [Fil.smul_step hc, Fil.step_clip_eq_ite, Fil.step_clip_eq_ite, Fil.smul_step hc]
    exact if_congr (by rw [div_le_iff₀' this, NNReal.coe_mul, mul_neg]) rfl
      (if_congr (by rw [div_le_iff₀' this, NNReal.coe_mul]) rfl rfl)
variable {N : Type} [RkLat N] (U : RkLat.IsUltra 𝒰 (DependentFamilyLattice L) N)
variable (hm : ∀ j i, mass (L j i) ≤ 1)
include hm
variable (hU : (𝒰 : Filter ℕ) ≤ atTop)
include hU
end Gr
end HeightLimitLattices

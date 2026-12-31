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
omit [∀ j, Nonempty (I j)] in
theorem exists_diagonal_mem_mostFilter (hU : (𝒰 : Filter ℕ) ≤ atTop) (p : ℕ → (Σ j, I j) → Prop) (h : ∀ n, ∀ᶠ i in mo 𝒰 I, p n i) :
    ∃ G ∈ mo 𝒰 I, ∀ n, ∀ᶠ j in (𝒰 : Filter ℕ), ∀ i, (⟨j, i⟩ : Σ j, I j) ∈ G → p n ⟨j, i⟩ := by
  have h' : ∀ n, Tendsto (complementProportion {i | ∀ k ∈ Finset.range (n + 1), p k i}) 𝒰 (𝓝 0) := fun n =>
    (show ∀ᶠ i in mo 𝒰 I, ∀ k ∈ Finset.range (n + 1), p k i from (eventually_all_finset _).2 fun k _ => h k)
  obtain ⟨m, hm, hp, -⟩ := diag_tendsto 𝒰 hU (fun n j => complementProportion {i | ∀ k ∈ Finset.range (n + 1), p k i} j < 1 / ((n : ℝ) + 1))
    (fun n => (h' n).eventually_lt_const (by positivity)) (fun _ _ _ => 0) (fun _ _ => 0) fun _ _ => tendsto_const_nhds
  refine ⟨{i | ∀ k ∈ Finset.range (m i.1 + 1), p k i}, ?_, fun n => (hm.eventually_ge_atTop n).mono fun j l i a =>
    a n (Finset.mem_range.2 (Nat.lt_succ_of_le l))⟩
  exact squeeze_zero' (.of_forall (proportion_nonneg _)) (hp.mono fun j a => (complementProportion_anti fun _ b => b).trans a.le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm)
theorem mean_le {j} (G : Set (Σ j, I j)) (f : I j → ℝ) {ε c : ℝ} (hε : 0 ≤ ε) (h : ∀ i, (⟨j, i⟩ : Σ j, I j) ∈ G → f i ≤ ε)
    (h' : ∀ i, (⟨j, i⟩ : Σ j, I j) ∉ G → f i ≤ c) : (weightAux (I j)).1 * ∑ i, f i ≤ ε + c * complementProportion G j := by
  have hp : (0 : ℝ) < card (I j) := Nat.cast_pos.2 card_pos
  have : ∑ i, f i ≤ ∑ i : I j, (ε + c * if (⟨j, i⟩ : Σ j, I j) ∉ G then 1 else 0) := Finset.sum_le_sum fun i _ => by
    by_cases a : (⟨j, i⟩ : Σ j, I j) ∈ G
    · simpa [a] using h i a
    · have := h' i a
      simp only [a, not_false_eq_true, if_true]; linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  refine (mul_le_mul_of_nonneg_left this (weightAux (I j)).2.le).trans (le_of_eq ?_)
  simp only [weightAux, complementProportion]
  field_simp
variable {L : ∀ j, I j → Type} [∀ j i, RkLat (L j i)]
abbrev DependentFamilyLattice (L : ∀ j, I j → Type) (j : ℕ) := FamD (weightAux (I j)) (I j) (L j)
abbrev FiltrationFamily (L : ∀ j, I j → Type) [∀ j i, RkLat (L j i)] := ∀ i : Σ j, I j, Fil (L i.1 i.2)
def td (z : FiltrationFamily L) (j : ℕ) : Fil (DependentFamilyLattice L j) := FamD.toFil _ fun i => z ⟨j, i⟩
def IsTightFamily (𝒰 : Ultrafilter ℕ) (z : FiltrationFamily L) : Prop := ∀ ε > 0, ∃ a : ℝ≥0, ∀ᶠ i in mo 𝒰 I, dist (z i) ((z i).clip a) ≤ ε
def cut (G : Set (Σ j, I j)) (z : FiltrationFamily L) : FiltrationFamily L := fun i => if i ∈ G then z i else 0
theorem IsTightFamily.ex (hU : (𝒰 : Filter ℕ) ≤ atTop) {z : FiltrationFamily L} (h : IsTightFamily 𝒰 z) :
    ∃ G ∈ mo 𝒰 I, ∀ G' ⊆ G, Fil.UniformlySquareIntegrable 𝒰 (td (cut G' z)) := by
  choose a ha using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨G, hG, k⟩ := exists_diagonal_mem_mostFilter hU _ ha
  refine ⟨G, hG, fun G' l ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨a n, (k n).mono fun j b => (abs_le_of_sq_le_sq' ?_ hε.le).2⟩
  rw [td, FamD.clip_toFiltration, FamD.dist_toFil]
  refine (mean_le Set.univ _ (c := 0) (sq_nonneg ε) (fun i _ => pow_le_pow_left₀ dist_nonneg ?_ 2)
    fun i k => absurd trivial k).trans (by simp)
  unfold cut
  split_ifs with m
  · exact (b i (l m)).trans hn.le
  · have : (0 : Fil (L j i)).clip (a n) = 0 := Fil.ext (funext fun s => by
      have := (a n).2
      rw [Fil.step_clip_eq_ite, Fil.zero_step]
      split_ifs <;> first | rfl | (exfalso; change (0 : ℝ) ≤ a n at this; linarith))
    rw [this, dist_self]; exact hε.le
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
omit [∀ j, Nonempty (I j)] in
theorem IsTightFamily.smul {z : FiltrationFamily L} (h : IsTightFamily 𝒰 z) (c : ℝ≥0) : IsTightFamily 𝒰 fun i => c • z i := fun ε hε => by
  obtain ⟨a, ha⟩ := h (ε / (c + 1)) (by positivity)
  refine ⟨c * a, ha.mono fun i k => ?_⟩
  rw [filtration_clip_smul, HCone.dist_smul]
  rw [le_div_iff₀ (by positivity)] at k
  nlinarith [dist_nonneg (x := z i) (y := (z i).clip a)]

variable {N : Type} [RkLat N] (U : RkLat.IsUltra 𝒰 (DependentFamilyLattice L) N)
variable (hm : ∀ j i, mass (L j i) ≤ 1)
include hm
variable (hU : (𝒰 : Filter ℕ) ≤ atTop)
include hU
end Gr
end HeightLimitLattices

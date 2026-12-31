import AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetSums.Laws
import AbelianVarieties.PadicPeriodBound.JetModuleSystems.Parts.Part07

open Filter Matrix Fintype
open scoped NNReal
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices JetTheory Classical FiniteVariables
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {Γ Δ Θ : Type}
theorem bin_le (t : ℝ) : Real.binEntropy t ≤ 1 := Real.binEntropy_le_log_two.trans (by linarith [Real.log_two_lt_d9])
theorem H_le [Fintype Γ] {Z : NameSampleSpace → Γ} (h : Loc Z) : H Z ≤ 1 + Real.log (card Γ) :=
  (H_le_fano h (Z (Classical.arbitrary _))).trans (add_le_add (bin_le _) (mul_le_of_le_one_left (Real.log_natCast_nonneg _) (eventProb_le_one _)))
theorem fz_near [Fintype Γ] [Fintype Δ] {E : NameSampleSpace → Γ} {E' : NameSampleSpace → Δ} (h : Loc E) (h' : Loc E') (f : Γ → Θ) (f' : Δ → Θ) {N : ℕ} (c : card Γ ≤ N) (c' : card Δ ≤ N)
    {m : ℝ} (p : pr (fun ω => f (E ω) ≠ f' (E' ω)) ≤ m) (l : m * Real.log N ≤ 1) : dist (FZ W (f ∘ E)) (FZ W (f' ∘ E')) ≤ 4 := by
  have r : ∀ {Γ : Type} [Fintype Γ] (E : NameSampleSpace → Γ) (f : Γ → Θ), card Γ ≤ N → (Set.range (f ∘ E)).ncard ≤ N := fun E f c =>
    (Set.ncard_le_ncard (Set.range_comp_subset_range E f) (Set.finite_range f)).trans ((Finite.card_range_le f).trans (Nat.card_eq_fintype_card.trans_le c))
  have l := (mul_le_mul_of_nonneg_right p (Real.log_natCast_nonneg N)).trans l
  have a := (condEntropy_le_fano (h.comp f) (h'.comp f') (r E f c)).trans (add_le_add (bin_le _) l)
  have a' := (condEntropy_le_fano (h'.comp f') (h.comp f) (r E' f' c')).trans (add_le_add (bin_le _) (le_of_eq_of_le (congrArg (· * _) (prob_congr₂ fun _ => ne_comm)) l))
  have s := H_mono ((h'.comp f').pair (h.comp f)) (Z' := pair (f ∘ E) (f' ∘ E')) fun _ _ e => congrArg Prod.swap e
  have k : ∀ y : ℝ, y ≤ 4 → √y ≤ 2 := fun y l => Real.sqrt_le_iff.2 ⟨zero_le_two, by linarith⟩
  exact (dist_varFiltration_le (h.comp f) (h'.comp f')).trans ((add_le_add (k _ (by linarith)) (k _ (by linarith))).trans (by norm_num))
end JetModuleSystems.U

import AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimeSets.Defs

open Matrix Filter Topology Fintype NumberField
noncomputable section
namespace MumfordTateTateForms.N
open MumfordTateTateForms.Q MumfordTateTateForms.T

theorem cnt_mono {A B : Set ℕ} (h : ∀ p, p.Prime → p ∈ A → p ∈ B) (X : ℕ) : cnt A X ≤ cnt B X := by
  unfold cnt
  refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, h p hp.2.1 hp.2.2⟩

theorem cnt_union (A B : Set ℕ) (X : ℕ) : cnt (A ∪ B) X ≤ cnt A X + cnt B X := by
  unfold cnt
  rw [← Nat.cast_add]
  refine Nat.cast_le.mpr ((Finset.card_le_card fun p hp => ?_).trans (Finset.card_union_le _ _))
  simp only [Finset.mem_filter, Finset.mem_union, Set.mem_union] at hp ⊢
  rcases hp with ⟨h1, h2, h3 | h3⟩
  · exact Or.inl ⟨h1, h2, h3⟩
  · exact Or.inr ⟨h1, h2, h3⟩

theorem primeSetCount_nonneg (B : Set ℕ) (X : ℕ) : 0 ≤ cnt B X := by
  unfold cnt; positivity

theorem primeSetCount_div_primeCounting_nonneg (B : Set ℕ) (X : ℕ) : 0 ≤ cnt B X / Nat.primeCounting X :=
  div_nonneg (primeSetCount_nonneg B X) (Nat.cast_nonneg _)

theorem tendsto_primeCounting_real_atTop : Tendsto (fun X : ℕ => (Nat.primeCounting X : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting

theorem Thin.mono {A B : Set ℕ} (hB : Thin B) (h : ∀ p, p.Prime → p ∈ A → p ∈ B) : Thin A := by
  unfold Thin at hB ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB
    (fun X => primeSetCount_div_primeCounting_nonneg A X)
    (fun X => div_le_div_of_nonneg_right (cnt_mono h X) (Nat.cast_nonneg _))

theorem Fat.of {A B C : Set ℕ} (hA : Fat A) (hB : Thin B) (h : ∀ p, p.Prime → p ∈ A → p ∈ B ∨ p ∈ C) : Fat C := by
  obtain ⟨c, hc, hA⟩ := hA
  unfold Thin at hB
  refine ⟨c / 2, by positivity, ?_⟩
  have hB' : ∀ᶠ X : ℕ in atTop, cnt B X / Nat.primeCounting X < c / 2 :=
    hB.eventually (gt_mem_nhds (half_pos hc))
  have hpos : ∀ᶠ X : ℕ in atTop, (0 : ℝ) < Nat.primeCounting X :=
    tendsto_primeCounting_real_atTop.eventually_gt_atTop 0
  filter_upwards [hA, hB', hpos] with X h1 h2 h3
  have h4 : cnt A X ≤ cnt B X + cnt C X :=
    (cnt_mono (B := B ∪ C) (fun p hp ha => h p hp ha) X).trans (cnt_union B C X)
  have h5 : cnt B X < c / 2 * Nat.primeCounting X := (div_lt_iff₀ h3).mp h2
  linarith

end MumfordTateTateForms.N

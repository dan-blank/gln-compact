import Motives.AbelianVarieties.Shtukas.Count.DitheredReadings
import Motives.AbelianVarieties.Shtukas.Count.MultiscaleUnionBound
import Motives.AbelianVarieties.Shtukas.Count.Cells
import Motives.AbelianVarieties.AlgebraicSystems
import GaussianModel.FiniteCovers.Algebraicity.Packing.FixedIndex
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Count
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Real Equiv

theorem fixed_index (n : ℕ) {ε : ℝ} (hε : 0 < ε) {C : ℕ} (hC : 421 ≤ C) :
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (B : ℕ) [NeZero B] (V T δ η : ℝ), 0 < log B → ε⁻¹ ≤ T → 1 ≤ T →
      log (Fintype.card ι) ≤ T → 0 < δ → δ * (4 * T) ^ C ≤ 1 → 4 * exp (V / 2 - T) ≤ (δ / 8) ^ 2 → 0 ≤ η →
      log (Fintype.card ι) + log B ≤ V * log B → 10000 * √(2 * (η * (V * log B) + 3 * √η)) ≤ √(log B) * δ / 8 →
      ∃ (m : ℕ) (s : Fin (m + 1) → ℝ), (∀ j, 1 ≤ s j) ∧ ∀ {N S : System} {α : Type} [Fintype α] {μ : α → ℝ}
      {Λ : ℝ → Rule N S α} {X : Type} [AddCommGroup X] [Finite X] {q : α → Setoid X} {k : ℕ} {K : α → ℝ},
      ι ≃ X → (∀ a, Dither (q a) B η k (K a)) → N.Exact → S.Exact → IsFlow μ Λ →
      ∃ Ξ : ℕ → Finset X, (∀ i, (Ξ i).Nonempty) ∧
        (∀ i < n, ∀ x ∈ Ξ i, ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (f : Ω → X),
          moved S (slide fun z : Ω × Fin B => f z.1 + z.2.1 • x) (S.oplus (S.oplus 0 (S.whole _ (-((i + 1) / (n + 2)))))
            (blend Λ s X fun a => (N.read (q a) + N.whole X (-1)))) ≤
          2 * √(log B) * (ε + 2 * δ) + 30000 * √(2 * log k)) ∧
        (∑ i ∈ Finset.range n, log (Fintype.card ι / (Ξ i).card)) / (n + 2) ≤
          ∑ a, μ a * K a + 2 * n := by
  intro ι _ _ B _ V T δ η B0 εT T1 hT δ0 δ1 tail η0 hV fano
  obtain ⟨m, s, one, hs⟩ := FiniteCoverTheory.DivisibilityMarkings.Packing.fixed_index n hε hC ι B V T δ η B0 εT T1 hT δ0 δ1 tail η0 hV fano
  exact ⟨m, s, one, fun g D hN hS fl => hs g (fun a => (D a).toAlg) hN.toAlg hS.toAlg fl.toAlg⟩

end ShtukaTheory.Count

import AbelianVarieties.PadicPeriodBound.ConeSystems.ChoiceOfPlaces
import AbelianVarieties.PadicPeriodBound.ConeSystems.TameInverse
import AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankEstimates.SolutionLift
import AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimeSets.RankDropPrimes

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N
variable {b : Base} {F : Fld} {ι κ : ExponentialSizeIndexSets b}

theorem most_rank {α β : ℕ → Type} [∀ j, Fintype (α j)] [∀ j, Fintype (β j)] (A : ∀ j, Matrix (α j) (β j) (𝓞 (F.L j)))
    (H n : ℕ → ℝ) (hn : ∀ j, 0 < n j) (C : ℝ) (h : ∀ᶠ j in (b.U : Filter ℕ), ∃ (u : α j → ℝ) (w : β j → ℝ), (∀ a, 0 ≤ u a) ∧ (∀ a, 0 ≤ w a) ∧
      (∀ x y (σ : F.L j →+* ℂ), ‖σ (A j x y)‖ ≤ Real.exp (u x + w y)) ∧
      ∑ a, u a + ∑ a, w a + card (β j) * Real.log (card (β j)) ≤ C * H j * n j) :
    ∀ᶠ v in Most b F H, Tendsto (fun j => (((up (A j)).rank : ℝ) - ((A j).map (v j).ρ).rank) / n j) b.U (𝓝 0) := by
  classical
  refine CountableGenerateSets.basic ⟨fun j v => (((up (A j)).rank : ℝ) - ((A j).map v.ρ).rank) / n j, ⟨fun j v => ?_, C, ?_⟩, rfl⟩
  · exact div_nonneg (sub_nonneg.2 (Nat.cast_le.2 (rankModIdeal_le_rank_map _ (IsFractionRing.injective _ _) v.I v.max (A j)))) (hn j).le
  · filter_upwards [h] with j ⟨u, w, hu, hw, hA, hs⟩ Q
    have := drop (A j) u w hu hw hA (Q.image Plc.I) (by simpa using fun v _ => v.max)
    rw [Finset.sum_image fun _ _ _ _ e => Plc.inj e] at this
    simp only [← mul_div_assoc]
    rw [← Finset.sum_div, div_le_iff₀ (hn j)]
    exact this.trans hs

end PeriodBoundConeSystems

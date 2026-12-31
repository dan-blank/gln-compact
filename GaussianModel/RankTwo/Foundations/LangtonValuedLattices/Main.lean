import GaussianModel.RankTwo.Foundations.LangtonValuedLattices.SampledSystems
import GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HullBound
import GaussianModel.RankTwo.Foundations.ValuedLimits.SubspaceLimit

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {A : P → K.Sub Unit} [HasLim A] {ε : ℝ}

theorem Weight.MeanLossTendstoZero.exists_flat (h : w.MeanLossTendstoZero A) (N : K.Sub Unit) (e : 0 < ε) : ∃ Y, (sampledSystem₂ N A).Iso Y ∧
    ∀ Λ ≥ 0, (∀ s > 0, w.hull Λ N A - ε ≤ Y.hullAt w s Λ) ∧ (w.SteadyUnderRelations A → w.hull Λ N A - ε ≤ (Y.map red).hull w Λ) := by
  obtain ⟨Y, i, k⟩ := Samp.exists_flat_of_tendsto (X := sampledSystem₂ N A) (w := w)
    (fun Λ l => by simpa [Samp.hull_sampled _ _ _ l] using tendsto_hullAt_atTop h Λ N) e
  refine ⟨Y, i, fun Λ l => ?_⟩
  rw [← Samp.hull_sampled N A w]
  exact ⟨k Λ l, fun s => ((Samp.steady_sampled_of_steadyUnderRelations s).iso i).le_hull_fibre (k Λ l)⟩

end RankTwoForms

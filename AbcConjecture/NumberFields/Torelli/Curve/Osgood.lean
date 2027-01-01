import AbcConjecture.NumberFields.Torelli.Curve.Corollaries
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.Holomorphic.Osgood

noncomputable section
namespace AbcNumberFields.Torelli
open Set Filter Metric
open scoped Topology ContDiff

namespace OsgoodLemma

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private theorem osgood_lines {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {U : Set E} (hU : IsOpen U) (hc : ContinuousOn f U)
    (h : ∀ x ∈ U, ∀ v, DifferentiableAt ℂ (fun t : ℂ => f (x + t • v)) 0) :
    AnalyticOnNhd ℂ f U := by
  intros; apply _root_.Abc.Holomorphic.analyticOnNhd_of_differentiableAt_lines <;> assumption

private theorem osgood {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {U : Set E} (hU : IsOpen U) (h : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U := by
  refine osgood_lines hU h.continuousOn fun x hx v => ?_
  have hf : DifferentiableAt ℂ f (x + (0 : ℂ) • v) := by
    simpa using h.differentiableAt (hU.mem_nhds hx)
  exact hf.comp (0 : ℂ) ((differentiableAt_const _).add (differentiableAt_id.smul_const v))

end OsgoodLemma

theorem osgoodLemmas_holds : OsgoodLemmasOf := fun {_} =>
  ⟨fun hU h => OsgoodLemma.osgood hU h, fun hU hc h => OsgoodLemma.osgood_lines hU hc h⟩

end AbcNumberFields.Torelli

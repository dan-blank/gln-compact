import AbcConjecture.NumberFields.Torelli.Curve.Corollaries
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.Holomorphic.Osgood

noncomputable section
namespace AbcNumberFields.Torelli
open Set Filter Metric
open scoped Topology ContDiff

namespace OsgoodLemma

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [FiniteDimensional ℂ E] [CompleteSpace F] in
private theorem differentiableAt_line {f : E → F} {U : Set E}
    (h : ∀ x ∈ U, ∀ v, DifferentiableAt ℂ (fun t : ℂ => f (x + t • v)) 0)
    {y v : E} {t : ℂ} (hy : y + t • v ∈ U) :
    DifferentiableAt ℂ (fun s : ℂ => f (y + s • v)) t := by
  have h1 := h _ hy v
  have e : (fun s : ℂ => f (y + s • v)) =
      (fun s : ℂ => f (y + t • v + s • v)) ∘ (fun s => s - t) := by
    ext s; simp only [Function.comp_apply, sub_smul]; congr 1; abel
  rw [e]
  refine DifferentiableAt.comp t ?_ (differentiableAt_id.sub_const t)
  simpa using h1

omit [NormedSpace ℂ F] [CompleteSpace F] in
private theorem exists_ball_bound {f : E → F} {U : Set E} (hU : IsOpen U) (hc : ContinuousOn f U)
    {x : E} (hx : x ∈ U) :
    ∃ r > 0, ∃ M, closedBall x (2 * r) ⊆ U ∧ ∀ z ∈ closedBall x (2 * r), ‖f z‖ ≤ M := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  have hsub : closedBall x (2 * (ε / 4)) ⊆ U :=
    (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall x (2 * (ε / 4))).exists_bound_of_continuousOn (hc.mono hsub)
  exact ⟨ε / 4, by positivity, M, hsub, hM⟩

omit [CompleteSpace F] in
private theorem clm_eq_sum_basis (L : E →L[ℂ] F) :
    L = ∑ i, ContinuousLinearMap.smulRightL ℂ E F
      (LinearMap.toContinuousLinearMap ((Module.finBasis ℂ E).coord i))
      (L (Module.finBasis ℂ E i)) := by
  ext u
  set b := Module.finBasis ℂ E
  conv_lhs => rw [← b.sum_repr u]
  rw [map_sum]
  simp [b]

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

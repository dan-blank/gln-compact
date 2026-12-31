import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.NormalisedGroupStatements
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SmoothStructures.Main

noncomputable section
namespace ProPGrothendieck.IR
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion ProPGrothendieck.HyperbolicCurves Topology
open scoped Pointwise Matrix
variable {p : ℕ} [Fact p.Prime]
section
variable {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q}
theorem continuous_and_cocycle_of_mem_Zc_padic {ψ : O →* ℂ_[p]} {c : O → ℂ_[p]} (m : c ∈ ContinuousTwistedCocycles ψ) : Continuous c ∧ ∀ u v, c (u * v) = c u + ψ u * c v := by
  induction m using Submodule.span_induction with
  | mem c m => exact m
  | zero => exact ⟨continuous_zero, by simp⟩
  | add a b _ _ s t => exact ⟨s.1.add t.1, fun u v => by simp only [Pi.add_apply, s.2, t.2]; ring⟩
  | smul a b _ s => exact ⟨s.1.const_smul a, fun u v => by simp only [Pi.smul_apply, s.2, smul_eq_mul]; ring⟩
theorem exists_continuousTwistedCocycle_extension {ζ : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ζ 0) {c : O → ℂ_[p]} (a : Continuous c) (b : ∀ u v, c (u * v) = c u + ζ u * c v) : ∃ c', NodalCurveWithGroup.IsCharacterCocyclePair O ζ c' ∧ ∀ u : O, c' u = c u := by
  classical
  have e : ∀ u : O, (if h : u.1 ∈ O then c ⟨u, h⟩ else 0) = c u := fun u => dif_pos u.2
  refine ⟨fun u => if h : u ∈ O then c ⟨u, h⟩ else 0, ⟨z.1, continuousOn_iff_continuous_domRestrict.2 (a.congr fun u => (e u).symm), z.2.2.1, fun u m v n => ⟨(z.2.2.2 u m v n).1, ?_⟩⟩, e⟩
  simp only [dif_pos m, dif_pos n, dif_pos (mul_mem m n)]
  exact b ⟨u, m⟩ ⟨v, n⟩
variable {h r : ℕ} {x : Ix h → Q} {i : Ix h} {e : Fin r → Ix h}
end
end ProPGrothendieck.IR

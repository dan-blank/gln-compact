import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.IsolatedRows
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Intertwining.Main
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Intertwining.Rows
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Intertwining.Commutators

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Matrix Pointwise
theorem z3_perm {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {n : ℕ} {x : Fin n → Q} (h : Fr p O x) (e : Equiv.Perm (Fin n)) : Fr p O (x ∘ e) := by
  obtain ⟨a, b, z, c, d⟩ := h
  refine ⟨a, b, z ∘ e, fun i => c _, fun P _ _ g w => ?_⟩
  simpa only [← Function.comp_assoc, Equiv.eq_comp_symm] using d P g (w ∘ e.symm)
end ProPGrothendieck.HyperbolicCurves

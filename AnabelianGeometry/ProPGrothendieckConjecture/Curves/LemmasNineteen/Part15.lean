import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part11
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.ConjugateValuations

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open IntermediateField Filter Topology PowerSeries
open scoped Pointwise
section
variable {p : ℕ} {Y : CharPTower p} {W : ValuationSubring Y.E} {s : Y.E}
theorem value_at_place_unique (v : IsPlaceTrivialOnConstants Y.k W) {a : Y.E} {c c' : Y.k} (h : Y.HasValueAtPlace₈ W a c) (h' : Y.HasValueAtPlace₈ W a c') : c = c' := by
  have := W.valuation.map_sub_lt h' h
  rw [sub_sub_sub_cancel_left, ← map_sub, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀, _root_.map_eq_zero, sub_eq_zero] at this
  exact this.resolve_right fun n => n (v.2 _ (isAlgebraic_algebraMap _))
end
end ProPGrothendieck.CurveTowers.S

import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.Statement

open MeasureTheory Topology
open scoped ENNReal Classical

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
variable {G G' Λ Λ' : Type} [Group G] [Group G'] [Group Λ] [Group Λ'] [MeasurableSpace G] [MeasurableSpace G']

lemma Exact.inj {j : Λ →* G} {D : Set G} (h : Exact j D) : Function.Injective j := fun a b e => by
  obtain ⟨c, hc, -⟩ := h.2 1
  exact (h.2 ((j a)⁻¹ * (j c * 1))).unique (by simpa using hc) (by simpa [e] using hc)

end GeneralLinearForms.JacquetLanglandsSteinberg

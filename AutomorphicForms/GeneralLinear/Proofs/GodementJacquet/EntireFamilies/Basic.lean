import AutomorphicForms.GeneralLinear.GodementJacquet.LocalMeasures

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConvolutionEquivariantMap
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem exists_entryBound₄ {K : Type} [NormedField K] {n : ℕ} (g : GL (Fin n) K) : ∃ C, HasEntriesBoundedBy C g := by
  obtain ⟨C, hC⟩ := Finite.bddAbove_range fun q : Fin n × Fin n => max ‖g.val q.1 q.2‖ ‖g.inv q.1 q.2‖
  exact ⟨C, fun a b => ⟨(le_max_left _ _).trans (hC (Set.mem_range_self (a, b))),
    (le_max_right _ _).trans (hC (Set.mem_range_self (a, b)))⟩⟩

end GeneralLinearForms.GodementJacquet.ConvolutionEquivariantMap

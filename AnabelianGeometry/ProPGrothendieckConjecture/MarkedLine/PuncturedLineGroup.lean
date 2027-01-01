import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.FreeQuotientExamples.PuncturedLine
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding

noncomputable section
namespace ProPGrothendieck.MarkedLine
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup
theorem openSubgroup_index_eq_prime_pow_of_proP {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] (h : SecondMomentDistributions.ProP p F) (U : OpenSubgroup F) :
    ∃ e, U.toSubgroup.index = p ^ e := by
  have := Subgroup.finiteIndex_of_finite_quotient (H := U.toSubgroup)
  obtain ⟨m, hm⟩ := h U.toSubgroup.normalCore (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.toSubgroup.normalCore_isClosed U.isClosed)) inferInstance
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow Fact.out).1 (hm ▸ Subgroup.index_dvd_of_le U.toSubgroup.normalCore_le)
  exact ⟨e, he⟩
open IntermediateField
end ProPGrothendieck.MarkedLine

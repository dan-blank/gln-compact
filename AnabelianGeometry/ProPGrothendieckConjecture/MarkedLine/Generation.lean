import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.ProfiniteLimits

noncomputable section
namespace ProPGrothendieck.MarkedLine

theorem finite_and_isPGroup_quotient_openNormal {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] (h : ∀ U : OpenSubgroup G, ∃ e, U.toSubgroup.index = p ^ e)
    (N : OpenNormalSubgroup G) : Finite (G ⧸ N.toSubgroup) ∧ IsPGroup p (G ⧸ N.toSubgroup) := by
  obtain ⟨e, he⟩ := h N.toOpenSubgroup
  exact ⟨Nat.finite_of_card_ne_zero (he.trans_ne (pow_ne_zero e hp.out.ne_zero)), .of_card he⟩

end ProPGrothendieck.MarkedLine

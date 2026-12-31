import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.Statements.HodgeTateGammaModules

namespace AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt MvPowerSeries Filter Topology Matrix

noncomputable section

section Lim

variable (p : ℕ) [Fact p.Prime]

instance neBot_nhdsNE_one_padicInt : (𝓝[≠] (1 : ℤ_[p])).NeBot := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
  refine ⟨1 + (p : ℤ_[p]) ^ k, ?_, ?_⟩
  · rw [Set.mem_compl_singleton_iff, Ne, add_eq_left]
    exact pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, PadicInt.norm_p_pow, _root_.zpow_neg, zpow_natCast,
      ← inv_pow]
    exact hk

theorem injective_rankOneBaseCp_iota : Function.Injective (rankOneBaseCp p).ι := by
  intro x y h
  have h' : (AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p).ιq (x : ℚ_[p]) = (AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p).ιq (y : ℚ_[p]) := h
  exact Subtype.val_injective ((AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p).ιq.injective h')

end Lim

end

end AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm

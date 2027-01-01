import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.FrattiniLevels
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.J Classical
open scoped Matrix
variable {p : ℕ} [Fact p.Prime]

theorem mem_frattini_iff_forall_zmod_character {P : Type} [Group P] [Finite P] (hP : IsPGroup p P) (x : P) : x ∈ frattini P ↔ ∀ φ : P →* Multiplicative (ZMod p), φ x = 1 := by
  refine ⟨fun hx φ => ?_, fun h => ?_⟩
  · haveI : Fact (Nat.card (Multiplicative (ZMod p))).Prime := ⟨by simpa using (Fact.out : p.Prime)⟩
    rcases ((frattini P).map φ).eq_bot_or_eq_top_of_prime_card with e | e
    · exact Subgroup.mem_bot.1 (e.le ⟨x, hx, rfl⟩)
    · have := Subgroup.comap_map_eq φ (frattini P)
      rw [e, Subgroup.comap_top, sup_comm] at this
      exact (frattini_nongenerating this.symm).ge (Subgroup.mem_top x)
  · simp only [frattini, Order.radical, Subgroup.mem_iInf, Set.mem_setOf_eq]
    intro M hM
    haveI := hP.isNilpotent
    haveI : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M normalizerCondition_of_isNilpotent hM
    haveI : Nontrivial (P ⧸ M) := QuotientGroup.nontrivial_iff.2 hM.1
    obtain ⟨φ, y, hy⟩ := lev_chr (hP.to_quotient M)
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective M y
    have a : M ≤ (φ.comp (QuotientGroup.mk' M)).ker := fun m hm => by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff m).2 hm, map_one]
    rcases a.eq_or_lt with e | e
    · exact e.ge (h _)
    · exact (hy ((hM.2 _ e).ge (Subgroup.mem_top y))).elim

variable (Y : ClosedProPSurfaceGroup p)
end ProPGrothendieck.CurveFamilyReduction

import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02

namespace AbsoluteGrothendieck.LevelTower.Rm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X}

theorem ramification_fin_over {L : Type} [Field L] [Algebra (RatFunc (Qb p)) L] [FiniteDimensional (RatFunc (Qb p)) L]
    [Algebra (Qb p) L] [IsScalarTower (Qb p) (RatFunc (Qb p)) L] (s : ValuationSubring (RatFunc (Qb p))) :
    {b : Place (Qb p) L | b.1.comap (algebraMap (RatFunc (Qb p)) L) = s}.Finite := by
  by_cases hne : ∃ b0 : Place (Qb p) L, b0.1.comap (algebraMap (RatFunc (Qb p)) L) = s
  · obtain ⟨b0, hb0⟩ := hne
    by_cases hinf : LiesOverInfty b0
    · refine (finite_liesOverInfty_thm (k := Qb p) (F := L)).subset ?_
      intro b hb
      simp only [Set.mem_ofPred_eq] at hb ⊢
      have h1 : algebraMap (RatFunc (Qb p)) L RatFunc.X ∉ b0.1 := fun hm =>
        (not_le.2 hinf) ((ValuationSubring.valuation_le_one_iff _ _).2 hm)
      have h2 : algebraMap (RatFunc (Qb p)) L RatFunc.X ∉ b.1 := by
        intro hm
        apply h1
        have : RatFunc.X ∈ b.1.comap (algebraMap (RatFunc (Qb p)) L) := ValuationSubring.mem_comap.2 hm
        rw [hb, ← hb0] at this
        exact ValuationSubring.mem_comap.1 this
      exact not_le.1 (fun h => h2 ((ValuationSubring.valuation_le_one_iff _ _).1 h))
    · obtain ⟨q, hq, hqi, hl⟩ := places_exists_lt b0 hinf
      refine (finite_liesOver_thm hq hqi).subset ?_
      intro b hb
      exact liesOver_of_comap_eq hl (hb.trans hb0.symm)
  · refine Set.finite_empty.subset ?_
    intro b hb
    exact hne ⟨b, hb⟩

end
end AbsoluteGrothendieck.LevelTower.Rm

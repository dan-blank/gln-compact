import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Statements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.RankFormulas.SchreierFormula
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.Rank

namespace AbsoluteGrothendieck.OpenSubgroupModule.Rel
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.T0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem freeSys_top {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {h : ℕ} {a : Fin h → V}
    (ha : FreeSys p V h a) : FreeSys p (⊤ : Subgroup V) h fun i => ⟨a i, Subgroup.mem_top _⟩ := by
  intro P _ _ hP v
  obtain ⟨t, ⟨t1, t2⟩, t3⟩ := ha P hP v
  refine ⟨t.comp (⊤ : Subgroup V).subtype, ⟨t1.comp_continuous continuous_subtype_val, t2⟩, fun s hs => ?_⟩
  have hc : Continuous (Subgroup.topEquiv (G := V)).symm := continuous_id.subtype_mk _
  rw [← t3 (s.comp (Subgroup.topEquiv (G := V)).symm.toMonoidHom) ⟨hs.1.comp_continuous hc, hs.2⟩]
  rfl

end
end AbsoluteGrothendieck.OpenSubgroupModule.Rel

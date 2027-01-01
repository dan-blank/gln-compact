import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointExistence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.AbelConverse.Conclusion
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.AbelConverse.EtaWellDefined


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lv Matrix
noncomputable section
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 (Ctx Mod Pt)
variable {p : ℕ} [Fact p.Prime]

theorem lr_frm_etaAt {X : Ctx p} {M : Mod X} (z : Pt M) (XX : Finset z.G.CC) (y : Fin (M.d + 1) → z.G.CC)
    (j k : Fin (M.d + 1)) : open Classical in
    z.G.frm (z.c j) (fun i => z.etaAt XX y i k) =
      ∑ x ∈ XX.filter (fun x => z.BlockHasPointAt x y), (z.m x : z.G.CC) * z.E x j k := by
  simp only [AbsoluteGrothendieck.L0.GaussField₂.frm, Pt.etaAt, Pt.E, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lr

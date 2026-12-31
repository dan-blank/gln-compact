import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.Notation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.AbelConverse.Conclusion

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.PointsSpecialisationsForms.Lr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem.PointsSpecialisationsForms.Lv Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem lr_etaAt_ne (hC : InC p) {X : Ctx p} {M : Mod X} (z : Pt M) (XX : Finset z.G.CC) (hXX : z.Reps XX)
    (y : Fin (M.d + 1) → z.G.CC) :
    z.etaAt XX y ≠ 0 ↔ ∃ j k, z.G.frm (z.c j) (fun i => z.etaAt XX y i k) ≠ 0 := by
  classical
  refine ⟨fun h => by_contra fun hn => h (funext fun i => funext fun k => ?_), fun ⟨j, k, h⟩ h0 => h ?_⟩
  · refine congrFun (lr_span_zero hC M z (fun i => z.etaAt XX y i k) (fun c hc => ?_)
      fun j => by_contra fun h1 => hn ⟨j, k, h1⟩) i
    simp only [GF.frm, Pt.etaAt, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x hx => ?_
    have := ((hC.cl1 X M z).2.2.2.2.2.2.2.2 x (hXX.1 x (Finset.mem_filter.1 hx).1)).2.2.1 c hc k
    rw [← mul_zero (z.m x : z.G.CC), ← this, GF.frm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp [GF.frm, h0]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.PointsSpecialisationsForms.Lr
end

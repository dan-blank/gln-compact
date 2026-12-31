import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.SubPadicGalois
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.ProPGroup
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.CommonKernel
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.ThreePoints

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {A : Cu X Y.Q}
theorem bz_eq_zero_of_weight_zero (tg : A.IsProPGroupOfCurve₂) (O : OpenSubgroup Y.Q) {e} (w : A.HasWeight₂ O.toSubgroup 0 e) : A.bz 1 e = 0 := by
  obtain ⟨J, hJ, rc, -⟩ := (co_holds p X Y.odd _ _ _ _ _ A.mp O).1
  replace rc := rc 2 (fun u => !![1, e u; 0, 1]) (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => by
    fin_cases i <;> fin_cases j
    exacts [continuousOn_const, w.1.2.1, continuousOn_const, continuousOn_const]) (by rw [trivial_cocycle_map_one w.1, Matrix.one_fin_two]) fun a ha b hb => by simp [trivial_cocycle_map_mul w.1 ha hb, add_comm]
  refine funext fun V => f1_holds p X Y.odd _ _ J (e ∘ A.π) rc (nearOne_mono (nearOne_inter ((galoisActionAndLayers_holds p X Y.odd _ A tg).2.2.1 ⊤).1 w.2) ?_) V V.2
  rintro s ⟨⟨κ, g, -⟩, h⟩
  refine (rc.2.2.2.2.2.1 1 one_pos).imp fun S a => ⟨a.1, fun u b => ?_⟩
  have m := (hJ u).1 (a.2 u b).1
  simpa [(g.2 u m.1).2.2] using h κ g _ m.2
end ProPGrothendieck.HyperbolicCurves

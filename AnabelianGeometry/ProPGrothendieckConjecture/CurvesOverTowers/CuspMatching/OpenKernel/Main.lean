import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.OpenKernel.Characters

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Pointwise
theorem go_co {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {A : HyperbolicCurves.Cu X Y.Q} {D D₂ : CurveWithCusps X} (lv : LevelsRanksParameters) (c : IsProPGroupOfCompletion A D) (l : D.IsCoveringWithSameCusps D₂) (K : OpenSubgroup Y.Q) (j : ∀ s, s ∈ D₂.J ↔ s ∈ A.LayerAutomorphismSet K.toSubgroup) :
    ∃ (h : ℕ) (x : Ix h → Y.Q) (e : Ix h → X.Au → ℤ_[p]), (∀ i, x i ∈ K ∧ D₂.IsPadicClass p (e i) ∧ ∀ s, A.π s = 1 → e i s = 0) ∧ ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair K.toSubgroup 1 c → ∀ s ∈ D₂.J, c (A.π s) = ∑ i, c (x i) * zC p (e i s) := by
  classical
  obtain ⟨h, x, sx⟩ := (systemsCocyclesSecondHomology_holds p Y K).1 K.isOpen
  obtain ⟨-, s2, s3, s4⟩ := (systemsCocyclesSecondHomology_holds p Y K).2 h x sx
  choose! n hn using s4
  have zi : Function.Injective (zC p) := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
  have d : ∀ i, ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair K.toSubgroup 1 l ∧ ∀ u ∈ K, l u = zC p (n u i) := fun i => by
    obtain ⟨ψ, l, a, b, e⟩ := (s2 1 0 (by simp) (Pi.single i 1)).1 (by simp [sy])
    have z := d1_mono le_rfl a (s3 1 0 ψ l (cocycle_one_zero _) a b.symm).1
    exact ⟨l, z, fun u m => by simp [hn u m l z, show ∀ k, l (x k) = _ from congrFun e, Pi.single_apply]⟩
  refine ⟨h, x, fun i => Set.indicator D₂.J fun s => n (A.π s) i, fun i => ?_, fun c z s m => by simp [hn _ ((j s).1 m).2 c z, m, mul_comm]⟩
  obtain ⟨f, z, e⟩ := d i
  refine ⟨sx.2.elim fun y o => o.1 i ▸ (y i).2, ⟨fun s a s' b => zi ?_, fun s a => Set.indicator_of_notMem a _, fun W w => ?_⟩, fun s o => Set.indicator_apply_eq_zero.2 fun _ => zi (by rw [o, ← e 1 (one_mem _), twistedCocycle_one_eq_zero z, map_zero])⟩
  · have a' := (j s).1 a
    have b' := (j s').1 b
    beta_reduce
    rw [Set.indicator_of_mem (mul_mem a b), Set.indicator_of_mem a, Set.indicator_of_mem b, map_add, A.mp.mul _ a'.1 _ b'.1, ← e _ (mul_mem a'.2 b'.2), ← e _ a'.2, ← e _ b'.2, (z.2.2.2 _ a'.2 _ b'.2).2]; simp
  obtain ⟨ε, e0, e1⟩ := Metric.mem_nhds_iff.1 w
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (z.2.1.isOpen_inter_preimage K.isOpen (Metric.isOpen_ball (x := 0) (ε := ε))) ⟨one_mem _, by simpa [twistedCocycle_one_eq_zero z] using e0⟩
  obtain ⟨H, o, r⟩ := go_op c N.toOpenSubgroup
  have le : H ≤ D₂.J := fun s m => (j s).2 ⟨((r s).1 m).1, (hN ((r s).1 m).2).1⟩
  refine ⟨H, (((lv p X Y.odd D).2.1 D₂ l).2.2.2.2 H).2 ⟨o, le⟩, fun s m => e1 ?_⟩
  have := hN ((r s).1 m).2
  simpa [le m, e _ this.1, norm_zC₂] using this.2
end ProPGrothendieck.CurvesOverTowers

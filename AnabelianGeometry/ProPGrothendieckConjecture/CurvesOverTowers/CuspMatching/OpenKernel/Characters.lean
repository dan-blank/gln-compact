import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.CompactAutomorphismGroup

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {D D' : CurveWithCusps X} {t b : X.Ω} {V : X.ValuationRings} {ρ : Qb p}
theorem go_geo (D : CurveWithCusps X) : D.J ≤ X.PointwiseFixingSubgroup X.ConstantField₃ ∧ PadicSimpsonCocycles.AutomorphismCondition X (· ∈ D.J) := D.lv.elim fun S h => ⟨h.2.1.le.trans (Fx_le_Fx_of_subset Set.subset_union_right), S, h.1, fun _ m => h.2.1.ge m⟩
theorem go_sh (sw : SheetWeierstrassFactorization) (p2 : p ≠ 2) (s : D.IsDiscSheet₂ t V ρ b) (l : D.IsCoveringWithSameCusps D') (i : ∀ s ∈ D.J, s • V = V → s ∈ D'.J) : ∃ ρ b, D'.IsDiscSheet₂ t V ρ b := by
  obtain ⟨s1, s2, s3, s4, -⟩ := s
  obtain ⟨r, c, r0, r1, r2, r3, r4⟩ := (sw p X p2 D.J ⟨t, b, 1, V, ρ⟩ s1 (fun s m => mem_Fx_iff_forall_apply_eq.2 fun x o => o.elim (mem_Fx_iff_forall_apply_eq.1 (s2 m) x) (mem_Fx_iff_forall_apply_eq.1 ((go_geo D).1 m) x)) (go_geo D).2 s4 fun s _ => map_one s).2.2 D'.J l.1.1 l.1.2.1 i
  obtain ⟨T, f, h⟩ := D.fin
  have e : ∀ a : Qb p, ∀ᶠ z : Qb p in 𝓝 0, a ≠ 0 → ‖z‖ < ‖a‖ := fun a => eventually_imp_distrib_left.2 fun o => (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using o)
  obtain ⟨z, ⟨z1, z2⟩, z0⟩ := ((((e r).and ((eventually_all_finite f).2 fun W _ => e (X.ev W t))).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  have k := Metric.closedBall_subset_closedBall (x := X.ev V t) (z1 r0).le
  have m : PadicSimpsonCocycles.SheetPlacesOverDisc X t V z c ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X t V r c := fun W w => ⟨⟨w.1.1, w.1.2.1, k w.1.2.2⟩, w.2⟩
  refine ⟨z, c, s1, l.1.1.trans s2, s3, ⟨z0, ⟨⟨r1.1.1, r1.1.2.1, Metric.mem_closedBall_self (norm_nonneg _)⟩, r1.2⟩, r2, fun y o => ⟨id, ?_, (r3 y (k o)).2.2⟩, fun s a W w u => r4 s a W (m w) (m u)⟩, fun W w o => by_contra fun n => ?_⟩
  · obtain ⟨W, w, rfl⟩ := (r3 y (k o)).2.1
    exact ⟨W, ⟨⟨w.1.1, w.1.2.1, o⟩, w.2⟩, rfl⟩
  obtain ⟨s, a, d⟩ := h W (l.2 ▸ o)
  have q := ev_smul_apply_of_fixes_c w.1.1 (fun y => mem_Fx_iff_forall_apply_eq.1 ((go_geo D).1 a) _ ⟨y, rfl⟩) w.1.2.1
  rw [mem_Fx_iff_forall_apply_eq.1 (s2 a) t rfl] at q
  exact (z2 _ d (q ▸ n)).not_ge (by simpa [s3, q] using w.1.2.2)
variable {Q : Type} [Group Q] [TopologicalSpace Q] {A : HyperbolicCurves.Cu X Q}
theorem go_op (c : IsProPGroupOfCompletion A D) (K : OpenSubgroup Q) : ∃ H, D.IsCoveringGroup H ∧ ∀ s, s ∈ H ↔ s ∈ A.LayerAutomorphismSet K.toSubgroup := by
  have o : A.π 1 = 1 := by simpa using A.mp.mul 1 (one_mem _) 1 (one_mem _)
  obtain ⟨S, a, d⟩ := A.mp.con K
  obtain ⟨T, e, f⟩ := (go_geo D).2
  refine ⟨⟨⟨⟨A.LayerAutomorphismSet K.toSubgroup, fun a b => ⟨mul_mem a.1 b.1, A.mp.mul _ a.1 _ b.1 ▸ mul_mem a.2 b.2⟩⟩, one_mem _, o ▸ one_mem _⟩, fun {s} a => ⟨inv_mem a.1, ?_⟩⟩,
    ⟨fun s m => c.2.2.le m.1, ⟨S ∪ T, a.union e, fun s m => ⟨c.2.2.ge (f s (Fx_le_Fx_of_subset (by grind) m)), d s (Fx_le_Fx_of_subset (by grind) m)⟩⟩, fun W w _ s m r =>
      ⟨c.2.2.ge m, (show A.π s = 1 from by_contra fun n => c.2.1 W ⟨w, s, c.2.2.ge m, r, n⟩) ▸ one_mem _⟩⟩, fun _ => .rfl⟩
  rw [eq_inv_of_mul_eq_one_left ((A.mp.mul _ (inv_mem a.1) _ a.1).symm.trans (by rw [inv_mul_cancel, o]))]
  exact inv_mem a.2
theorem go_ker [IsTopologicalGroup Q] {O : Subgroup Q} (o : IsOpen (O : Set Q)) {ζ : CharacterSpace₂ p O} (tr : HyperbolicCurves.Tr ζ) : ∃ K : OpenSubgroup Q, ∀ u, u ∈ K ↔ u ∈ O ∧ ζ.1 u = 1 := by
  have z0 := ζ.2.1
  let K : Subgroup Q := ⟨⟨⟨{u ∈ O | ζ.1 u = 1}, fun a b => ⟨mul_mem a.1 b.1, by rw [(z0.2.2.2 _ a.1 _ b.1).1, a.2, b.2, mul_one]⟩⟩, one_mem _, z0.2.2.1⟩,
    fun {a} b => ⟨inv_mem b.1, by simpa [b.2, z0.2.2.1] using (z0.2.2.2 _ b.1 _ (inv_mem b.1)).1.symm⟩⟩
  obtain ⟨k, t⟩ := tr
  have f : {w : ℂ_[p] | w ^ p ^ k = 1 ∧ w ≠ 1}.Finite := (Polynomial.nthRoots (p ^ k) (1 : ℂ_[p])).finite_toSet.subset fun w a => (Polynomial.mem_nthRoots (NeZero.pos _)).2 a.1
  have oK : IsOpen (K : Set Q) := by
    convert z0.1.isOpen_inter_preimage o f.isClosed.isOpen_compl using 1
    exact Set.ext fun u => and_congr_right fun a => by simp [t u a]
  exact ⟨⟨K, oK⟩, fun _ => .rfl⟩
end ProPGrothendieck.CurvesOverTowers

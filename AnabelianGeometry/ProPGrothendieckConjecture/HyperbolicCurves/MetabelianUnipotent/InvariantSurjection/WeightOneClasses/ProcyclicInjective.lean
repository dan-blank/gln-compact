import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.WeightOneClasses.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Forms.BasePointsAssembly
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Open.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.Proportionality

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q}
theorem div_mem_constants_of_vanishing_at_zeros (hp : p ≠ 2) {G H : X.Ω} (g : A.Gd ⊤ G) (h : A.Lw ⊤ H) (z : ∀ W : A.P, X.ev W G = 0 → X.ev W H = 0) : H / G ∈ X.ConstantField₃ := isAlgebraic_Qb_iff_mem_Cs.1 (by_contra fun tr => by
  obtain ⟨Z, v, m, e⟩ := PP_singleton_nonempty (X := X) (t := (H / G)⁻¹) (fun a => tr (IsAlgebraic.inv_iff.1 a)) 0
  refine (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 ((ev_eq_zero_iff_valuation_lt_one v m).1 e)).elim (fun o => tr (inv_eq_zero.1 o ▸ isAlgebraic_zero)) fun o => o ?_
  rw [inv_inv]
  by_cases y : Z ∈ X.PP A.t A.Bᶜ
  · by_cases o : X.ev Z G = 0
    · exact div_mem_of_valuation_le₄ ((valuation_le_valuation_local_parameter (O := ⊤) hp ⟨Z, y⟩ h.1 ((ev_eq_zero_iff_valuation_lt_one v (h.2.1 ⟨Z, y⟩)).1 (z ⟨Z, y⟩ o))).trans (g.2.2 ⟨Z, y⟩ o).ge)
    · exact (div_mem_and_ev_div v (h.2.1 ⟨Z, y⟩) (g.1.2.1 ⟨Z, y⟩) o).1
  obtain ⟨w, w', k⟩ := exists_pm_iff_pl_and_notMem_PP.2 ⟨v, y⟩
  rw [← mul_div_mul_left H G (c := w') (by
    rcases k with ⟨-, rfl, rfl⟩ | ⟨-, n, -, rfl⟩
    exacts [sub_const_ne_zero_of_transcendental₂ A.mp.rc.1 _, neg_ne_zero.2 fun o => n (o ▸ zero_mem _)])]
  refine (g.2.1 Z w w' k).elim (fun o => (div_mem_and_ev_div v (h.2.2 Z w w' k).1 (g.1.2.2 Z w w' k).1 o).1) fun o => div_mem_of_valuation_le₄ (o.2.2.2 _ (fun s m => ?_) ((h.2.2 Z w w' k).2.resolve_left o.1))
  obtain ⟨a1, a2⟩ := mem_Fx_insert_Cs_iff.1 (mem_fixing_coordinate_of_mem_preimage (O := ⊤) m)
  rw [map_mul, h.1 s m]
  rcases k with ⟨-, rfl, rfl⟩ | ⟨-, -, -, rfl⟩ <;> simp [a1, a2])
theorem eq_one_of_hom_eq_zero_procyclic [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (pr : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) {l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) {w y q : Q}
    (a : y ∈ closure (Set.range fun n : ℕ => w ^ n)) (b : q ∈ closure (Set.range fun n : ℕ => w ^ n)) (c : l y ≠ 0) (d : l q = 0) : q = 1 := by_contra fun n => by
  have k := continuousOn_univ.1 z.2.1
  have w0 : 0 < ‖l w‖ := norm_pos_iff.2 fun o => c (closure_minimal (by rintro _ ⟨i, rfl⟩; simp [trivial_cocycle_map_pow z trivial, o]) (isClosed_eq k continuous_const) a)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := q)) (Ne.symm n)
  obtain ⟨e, he⟩ := pr N.toOpenSubgroup
  obtain ⟨_, ⟨a1, a2⟩, i, rfl⟩ := mem_closure_iff.1 b _ ((N.isOpen.preimage (continuous_const_mul q⁻¹)).inter (isOpen_lt k.norm (continuous_const (y := (p : ℝ) ^ (-e : ℤ) * ‖l w‖))))
    ⟨by simp, by simpa [d] using mul_pos (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-e : ℤ)) w0⟩
  rw [Set.mem_ofPred_eq, trivial_cocycle_map_pow z trivial, norm_mul, ← map_natCast (zC p), norm_zC₂, ← Int.cast_natCast] at a2
  obtain ⟨j, rfl⟩ : p ^ e ∣ i := by exact_mod_cast PadicInt.norm_int_le_pow_iff_dvd.1 (lt_of_mul_lt_mul_right a2 w0.le).le
  have := N.isNormal'
  exact hN (inv_mem_iff.1 ((mul_mem_cancel_right (by beta_reduce; rw [pow_mul, ← he]; exact pow_mem (N.toSubgroup.pow_index_mem w) j)).1 a1)) rfl
end
end ProPGrothendieck.HyperbolicCurves

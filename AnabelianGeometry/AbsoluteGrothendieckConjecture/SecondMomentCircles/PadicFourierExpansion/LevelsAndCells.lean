import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.LatticeDistributions

namespace AbsoluteGrothendieck.SecondMomentDistributions.D
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem d_sum_apply {X α : Type} [TopologicalSpace X] (s : Finset α)
    (F : α → LocallyConstant X ℂ_[p]) (x : X) : (∑ a ∈ s, F a) x = ∑ a ∈ s, F a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LocallyConstant.add_apply, ih]

theorem existsClopenIndicator_holds : TopologicalExistenceClaim p := by
  intro X _ S hS
  refine ⟨LocallyConstant.charFn ℂ_[p] hS, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact (LocallyConstant.charFn_eq_one ℂ_[p] x hS).2 hx
  · exact (LocallyConstant.charFn_eq_zero ℂ_[p] x hS).2 hx

theorem invPrimePow_anti {m n : ℕ} (h : n ≤ m) : InvPrimePow₂ p m ≤ InvPrimePow₂ p n := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  exact zpow_le_zpow_right₀ hp1 (neg_le_neg (by exact_mod_cast h))

theorem invPrimePow_pos (n : ℕ) : 0 < InvPrimePow₂ p n := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact zpow_pos hp _

theorem d_lev_mono {ι Y : Type} {f : Lat p ι → Y} {n m : ℕ} (hf : Lev p f n) (h : n ≤ m) :
    Lev p f m := fun x y hxy => hf x y fun i => (hxy i).trans (invPrimePow_anti h)

theorem locallyConstantHasLevel_holds : LocallyConstantHasLevel p := by
  intro ι _ Y f
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨δ, hδ, hc⟩ := lebesgue_number_lemma_of_metric (s := Set.univ) isCompact_univ
    (c := fun y : Y => f ⁻¹' {y}) (fun y => f.isLocallyConstant.isOpen_fiber y)
    (fun x _ => Set.mem_iUnion.2 ⟨f x, rfl⟩)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (inv_lt_one_of_one_lt₀ hp1)
  refine ⟨n, fun x y hxy => ?_⟩
  obtain ⟨c, hc'⟩ := hc x (Set.mem_univ _)
  have hyb : y ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i
    rw [dist_eq_norm, ← norm_neg, neg_sub]
    calc ‖x i - y i‖ ≤ InvPrimePow₂ p n := hxy i
      _ < δ := by simpa [InvPrimePow₂, zpow_neg, zpow_natCast, inv_pow] using hn
  have h1 := hc' hyb
  have h2 := hc' (Metric.mem_ball_self hδ)
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
  rw [h2, h1]

theorem d_norm_sub_le_iff (z w : ℤ_[p]) (n : ℕ) :
    ‖z - w‖ ≤ InvPrimePow₂ p n ↔ PadicInt.toZModPow n z = PadicInt.toZModPow n w := by
  rw [InvPrimePow₂, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, sub_eq_zero]

def d_lift {ι : Type} {n : ℕ} (a : ι → ZMod (p ^ n)) : Lat p ι :=
  fun i => (((a i).val : ℕ) : ℤ_[p])

theorem d_toZModPow_lift {ι : Type} {n : ℕ} (a : ι → ZMod (p ^ n)) (i : ι) :
    PadicInt.toZModPow n (d_lift a i) = a i := by
  simp [d_lift]

def d_res {ι : Type} (n : ℕ) (x : Lat p ι) : ι → ZMod (p ^ n) :=
  fun i => PadicInt.toZModPow n (x i)

theorem d_mem_cell_lift {ι : Type} {n : ℕ} (a : ι → ZMod (p ^ n)) (x : Lat p ι) :
    x ∈ cell p n (d_lift a) ↔ d_res n x = a := by
  simp only [cell, Set.mem_ofPred_eq]
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [← InvPrimePow₂, d_norm_sub_le_iff, d_toZModPow_lift]
  rfl

theorem d_cell_clopen {ι : Type} [Finite ι] (n : ℕ) (a : Lat p ι) : IsClopen (cell p n a) := by
  have : cell p n a = ⋂ i, (fun x : Lat p ι => x i) ⁻¹' Metric.closedBall (a i) (InvPrimePow₂ p n) := by
    ext x
    simp [cell, Metric.mem_closedBall, dist_eq_norm]
  rw [this]
  exact isClopen_iInter_of_finite fun i =>
    (IsUltrametricDist.isClopen_closedBall (a i) (invPrimePow_pos n).ne').preimage (continuous_apply i)

theorem exists_level_locallyConstant_lattice {ι : Type} [Fintype ι] (f : LocallyConstant (Lat p ι) ℂ_[p]) :
    ∃ n, Lev p f n := locallyConstantHasLevel_holds (p := p) ι ℂ_[p] f

end
end AbsoluteGrothendieck.SecondMomentDistributions.D

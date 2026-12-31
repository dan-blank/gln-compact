import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.OuterActionStatements
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.InnerGroupReducible
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Descent

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
section
variable {p : ℕ} [Fact p.Prime]
theorem exists_uniform_norm_bound_homs (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) {O : Subgroup Y.Q} (o : IsOpen (O : Set Y.Q)) {ε : ℝ} (e0 : 0 < ε) : ∃ N : OpenSubgroup Y.Q, N.toSubgroup ≤ O ∧
    ∀ y ∈ N, ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → ∀ B, (∀ v, ‖l v‖ ≤ B) → ‖l y‖ ≤ ε * B := by
  classical
  obtain ⟨n, x, hx⟩ := (SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y O).1 o
  obtain ⟨-, -, -, a3⟩ := (SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y O).2 n x hx
  obtain ⟨-, z, xz, s⟩ := hx
  replace a3 : ∀ u ∈ O, ∃ v : _ → ℤ_[p], ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → l u = ∑ i, zC p (v i) * l (z i) := fun u m => (a3 u m).imp fun v h l k => by
    simpa only [xz] using h l ⟨continuousOn_const, k.1.continuousOn, rfl, fun a u b v => ⟨by simp, by simpa using k.2.2 a u b v⟩⟩
  choose l cl h1 h2 using fun i : Fin n ⊕ Fin n => FinitelyGeneratedFields.et_ex s (fun k => if i = .inl k then 1 else 0) fun k => if i = .inr k then 1 else 0
  have hl : ∀ i k, (l i (z k)).toAdd = if i = k then 1 else 0 := fun i k => by
    cases k
    exacts [h1 i _, h2 i _]
  choose t zt ht using fun i => exists_extension_of_additive_on_open o (fun u => zC p (l i u).toAdd) (SurfaceActionWeightCriterion.continuous_zC.comp (continuous_toAdd.comp (cl i))) (by simp)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o.inter (isOpen_iInter_of_finite fun i => isOpen_lt (zt i).1.norm (continuous_const (y := ε))))
    ⟨O.one_mem, Set.mem_iInter.2 fun i => by simpa [show t i 1 = _ from ht i 1] using e0⟩
  refine ⟨N.toOpenSubgroup, fun y m => (hN m).1, fun y m f hf B b => ?_⟩
  obtain ⟨v, hv⟩ := a3 y (hN m).1
  have b0 := (norm_nonneg _).trans (b 1)
  rw [hv f hf]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  have := hv _ (zt i)
  simp only [ht, hl, apply_ite (zC p), map_one, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
  rw [norm_mul, ← this]
  exact mul_le_mul (Set.mem_iInter.1 (hN m).2 i).le (b _) (norm_nonneg _) e0.le
variable {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q}
theorem z1_ho {l : Q → ℂ_[p]} (h : IsZeroExtendedHom O l) {c : MulAut Q} (k : Continuous c) (e : ∀ y, c y ∈ O ↔ y ∈ O) : IsZeroExtendedHom O (l ∘ c) :=
  ⟨h.1.comp k, fun x m => h.2.1 _ (mt (e x).1 m), fun x m y n => (congrArg l (map_mul c x y)).trans (h.2.2 _ ((e x).2 m) _ ((e y).2 n))⟩
theorem torsionFree_on_homology_near_one [CompactSpace Q] {N : Subgroup Q} (le : N ≤ O) (H : ∀ y ∈ N, ∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → ∀ B, (∀ v, ‖l v‖ ≤ B) → ‖l y‖ ≤ ‖(p : ℂ_[p])‖ / 2 * B) (n : ℕ) :
    n ≠ 0 → ∀ c : MulAut Q, Continuous c → (∀ q, (c q)⁻¹ * q ∈ N) → (∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → l ∘ ⇑(c ^ n) = l) → ∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → l ∘ c = l := by
  have hp : p.Prime := Fact.out
  have pw : ∀ c : MulAut Q, (∀ q, (c q)⁻¹ * q ∈ N) → ∀ (i : ℕ) q, ((c ^ i) q)⁻¹ * q ∈ N := fun c a i q => by
    induction i with
    | zero => simp
    | succ i ih => simpa [pow_succ', mul_assoc] using mul_mem (a ((c ^ i) q)) ih
  have io : ∀ c : MulAut Q, (∀ q, (c q)⁻¹ * q ∈ N) → ∀ y, c y ∈ O ↔ y ∈ O := fun c a y =>
    ⟨fun m => by simpa using mul_mem m (le (a y)), fun m => by simpa using mul_mem m (inv_mem (le (a y)))⟩
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | mul a b ha hb =>
    exact fun z c k s f => ha (left_ne_zero_of_mul z) c k s (hb (right_ne_zero_of_mul z) _ (by
      clear * - k
      induction a with
      | zero => exact continuous_id
      | succ a i => rw [pow_succ]; exact i.comp k) (pw c s a) (by rwa [← pow_mul]))
  | prime q hq =>
    intro _ c k s f l h
    have h' := z1_ho h k (io c s)
    have w : IsZeroExtendedHom O (l ∘ c - l) := ⟨h'.1.sub h.1, fun x m => by simp [h.2.1 x m, show l (c x) = 0 from h'.2.1 x m], fun x m y n => by
      simp only [Pi.sub_apply, h.2.2 x m y n, h'.2.2 x m y n]; ring⟩
    obtain ⟨y, -, mx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty w.1.norm.continuousOn
    suffices ‖(l ∘ c - l) y‖ ≤ 0 from sub_eq_zero.1 (funext fun v => norm_le_zero_iff.1 ((mx trivial).trans this))
    by_cases m : y ∈ O
    swap
    · simp only [w.2.1 y m, norm_zero, le_refl]
    have t : ∑ i ∈ Finset.range q, (l ∘ c - l) ((c ^ i) y) = 0 := by
      have := Finset.sum_range_sub (fun i => l ((c ^ i) y)) q
      simpa [pow_succ', show l ((c ^ q) y) = l y from congrFun (f l h) y] using this
    have u : (q : ℂ_[p]) * (l ∘ c - l) y = ∑ i ∈ Finset.range q, (l ∘ c - l) (((c ^ i) y)⁻¹ * y) := by
      rw [← zero_add (Finset.sum _ _), ← t, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => (w.2.2 _ ((io _ (pw c s i) y).2 m) _ (le (pw c s i y))).symm]
      simp [mul_sub]
    have v := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := Finset.range q) (by positivity) fun i _ => H _ (pw c s i y) _ w _ fun v => mx (Set.mem_univ v)
    have r : ‖(p : ℂ_[p])‖ ≤ ‖(q : ℂ_[p])‖ := by
      obtain rfl | d := eq_or_ne p q
      · rfl
      rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) q, norm_algebraMap', Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp hq).2 d)]
      exact SurfaceActionWeightCriterion.norm_p_padicComplex_lt_one.le
    have r0 : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
    rw [← u, norm_mul] at v
    nlinarith [norm_nonneg ((l ∘ c - l) y)]
end
end ProPGrothendieck.IR

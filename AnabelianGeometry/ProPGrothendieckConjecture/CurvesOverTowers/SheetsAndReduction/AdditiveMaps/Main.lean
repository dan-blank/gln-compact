import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.FaithfulPart
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.AdditiveMaps.Lemmas
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A U B : CurveWithCusps X} {M M' : Type} [AddCommGroup M] [AddCommGroup M'] {l l' : X.Au → M} {s g : X.Au}
theorem s5_gi {P Q : X.Au → Prop} (a : AutomorphismCondition X P) (b : AutomorphismCondition X Q) : AutomorphismCondition X fun s => P s ∧ Q s :=
  let ⟨S, a1, a2⟩ := a; let ⟨T, b1, b2⟩ := b
  ⟨S ∪ T, a1.union b1, fun s m => ⟨a2 s (Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_left) m), b2 s (Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_right) m)⟩⟩
theorem s5_gm {P Q : X.Au → Prop} (a : AutomorphismCondition X P) (h : ∀ s, P s → Q s) : AutomorphismCondition X Q := a.imp fun _ o => ⟨o.1, fun s m => h s (o.2 s m)⟩
theorem curveGroup_mem_near_one (A : CurveWithCusps X) : AutomorphismCondition X (· ∈ A.J) := A.lv.imp fun _ o => ⟨o.1, fun _ m => o.2.1.ge m⟩
theorem s5_cs (m : s ∈ A.J) (a : Qb p) : s (X.c a) = X.c a := let ⟨_, _, e, _⟩ := A.lv; mem_Fx_iff_forall_apply_eq.1 (e.le m) _ (.inr ⟨a, rfl⟩)
def monoidHomOfAdditiveMap (ad : ∀ s ∈ A.J, ∀ s' ∈ A.J, l (s * s') = l s + l s') : A.J →* Multiplicative M := .mk' (fun s => .ofAdd (l s)) fun a b => ad _ a.2 _ b.2
theorem additiveMap_zpow (h : A.IsHomExtendedByZero (pure 0) l) (m : s ∈ A.J) (a : ℤ) : l (s ^ a) = a • l s := (monoidHomOfAdditiveMap h.1).map_zpow ⟨s, m⟩ a
theorem additiveMap_pow (h : A.IsHomExtendedByZero (pure 0) l) (m : s ∈ A.J) (a : ℕ) : l (s ^ a) = a • l s := (monoidHomOfAdditiveMap h.1).map_pow ⟨s, m⟩ a
theorem additiveMap_inv_mul (h : A.IsHomExtendedByZero (pure 0) l) (m : g ∈ A.J) (m' : s ∈ A.J) : l (g⁻¹ * s) = l s - l g := by
  rw [h.1 _ (inv_mem m) _ m', show l g⁻¹ = -l g from (monoidHomOfAdditiveMap h.1).map_inv ⟨g, m⟩, neg_add_eq_sub]
theorem s5_in (h : A.IsHomExtendedByZero (pure 0) l) (m : g ∈ A.J) : cj M g l = l := funext fun s => by
  show l (g⁻¹ * s * g) = l s
  by_cases o : s ∈ A.J
  · rw [h.1 _ (mul_mem (inv_mem m) o) _ m, additiveMap_inv_mul h m o, sub_add_cancel]
  · rw [h.2.1 s o, h.2.1 _ fun k => o ((A.J.mul_mem_cancel_left (inv_mem m)).1 ((A.J.mul_mem_cancel_right m).1 k))]
theorem additiveMap_pure_zero_iff : A.IsHomExtendedByZero (pure 0) l ↔ (∀ s ∈ A.J, ∀ s' ∈ A.J, l (s * s') = l s + l s') ∧ (∀ s ∉ A.J, l s = 0) ∧ AutomorphismCondition X (l · = 0) ∧ ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → V ∉ A.C → ∀ s ∈ A.J, s • V = V → l s = 0 :=
  and_congr_right fun ad => and_congr_right fun _ => ⟨fun o => let ⟨_, a, b⟩ := o {0} rfl; ⟨s5_gm a.2.1 b, fun V v n s m e => b s (a.2.2 V v n s m e)⟩, fun o W w =>
    ⟨(monoidHomOfAdditiveMap ad).ker.map A.J.subtype, ⟨Subgroup.map_subtype_le _, s5_gm (s5_gi (curveGroup_mem_near_one A) o.1) fun s k => ⟨⟨s, k.1⟩, k.2, rfl⟩, fun V v n s m e => ⟨⟨s, m⟩, o.2 V v n s m e, rfl⟩⟩, by
      rintro _ ⟨s, k, rfl⟩
      exact (congrArg (· ∈ W) (show l s = 0 from k)).mpr w⟩⟩
theorem s5_cm (f : M →+ M') (h : A.IsHomExtendedByZero (pure 0) l) : A.IsHomExtendedByZero (pure 0) (f ∘ l) :=
  let ⟨a, b, c, d⟩ := additiveMap_pure_zero_iff.1 h
  additiveMap_pure_zero_iff.2 ⟨fun s m s' m' => by simp [a s m s' m'], fun s m => by simp [b s m], s5_gm c fun s o => by simp [o], fun V v n s m e => by simp [d V v n s m e]⟩
theorem s5_ad (h : A.IsHomExtendedByZero (pure 0) l) (h' : A.IsHomExtendedByZero (pure 0) l') : A.IsHomExtendedByZero (pure 0) (l + l') :=
  let ⟨a, b, c, d⟩ := additiveMap_pure_zero_iff.1 h; let ⟨a', b', c', d'⟩ := additiveMap_pure_zero_iff.1 h'
  additiveMap_pure_zero_iff.2 ⟨fun s m s' m' => by simp only [Pi.add_apply, a s m s' m', a' s m s' m', add_add_add_comm], fun s m => by simp [b s m, b' s m], s5_gm (s5_gi c c') fun s o => by simp [o.1, o.2],
    fun V v n s m e => by simp [d V v n s m e, d' V v n s m e]⟩
theorem ncard_torsion_ratModInt_hom_eq_ncard_zmod_hom (A : CurveWithCusps X) {m : ℕ} (m0 : 0 < m) : {h : X.Au → RatModInt₂ | A.IsHomExtendedByZero (pure 0) h ∧ m • h = 0}.ncard = {l : X.Au → ZMod m | A.IsHomExtendedByZero (pure 0) l}.ncard := by
  obtain ⟨ι, i, r⟩ := exists_injective_zmod_addCircle_onto_torsion m0
  rw [← Set.ncard_image_of_injective _ (i.comp_left (α := X.Au))]
  refine congrArg _ (Set.ext fun h => ⟨fun o => ?_, ?_⟩)
  · choose l hl using fun s => r (h s) (congrFun o.2 s)
    obtain ⟨a, b, c, d⟩ := additiveMap_pure_zero_iff.1 o.1
    have z : ∀ s, h s = 0 → l s = 0 := fun s e => i (by rw [hl, e, map_zero])
    exact ⟨l, additiveMap_pure_zero_iff.2 ⟨fun s m s' m' => i (by rw [map_add, hl, hl, hl, a s m s' m']), fun s m => z s (b s m), s5_gm c z, fun V v n s m e => z s (d V v n s m e)⟩, funext hl⟩
  · rintro ⟨l, o, rfl⟩
    exact ⟨s5_cm ι o, funext fun s => (map_nsmul ι m _).symm.trans (by simp)⟩
theorem additiveMap_conjAction_of_smul_cusps (n : ∀ s, g⁻¹ * s * g ∈ B.J ↔ s ∈ B.J) (c : ∀ V ∈ B.C, g • V ∈ B.C) (h : B.IsHomExtendedByZero (pure 0) l) : B.IsHomExtendedByZero (pure 0) (cj M g l) := by
  obtain ⟨a, b, ⟨S, s1, s2⟩, d⟩ := additiveMap_pure_zero_iff.1 h
  refine additiveMap_pure_zero_iff.2 ⟨fun s m s' m' => (congrArg l (by group)).trans (a _ ((n s).2 m) _ ((n s').2 m')), fun s m => b _ (mt (n s).1 m), ⟨g '' S, s1.image _, fun s m => s2 _ (mem_Fx_iff_forall_apply_eq.2 fun x o => ?_)⟩,
    fun V v k s m e => d (g⁻¹ • V) (Pl_smul_valuationSubring v _) (fun o => k (by simpa using c _ o)) _ ((n s).2 m) (by rw [mul_smul, smul_inv_smul, mul_smul, e])⟩
  refine g.symm_apply_eq.2 (mem_Fx_iff_forall_apply_eq.1 m _ (o.imp (fun o => ⟨x, o, rfl⟩) ?_))
  rintro ⟨y, rfl⟩
  exact ⟨_, c_res_eq_apply_c g y⟩
theorem s5_ev (m : s ∈ A.J) {f : X.Ω} (e : s f = f) (V : X.ValuationRings) : X.ev (s • V) f = X.ev V f :=
  congrArg Classical.epsilon (funext fun a => propext (by rw [← valuation_smul_apply_lt_one_iff (s := s) (V := V), map_sub s, e, s5_cs m]))
variable (U) in
def s5D (q : ℕ) : Submodule ℤ (X.Au → RatModInt₂) where
  carrier := {h | IsPrimaryTorsionCharacter U q h}
  zero_mem' := ⟨additiveMap_pure_zero_iff.2 ⟨by simp, by simp, ⟨∅, Set.finite_empty, by simp⟩, by simp⟩, 0, by simp⟩
  add_mem' := fun ⟨a, k, b⟩ ⟨a', k', b'⟩ => ⟨s5_ad a a', k + k', by rw [smul_add, f2_mono (by omega) b, f2_mono (by omega) b', add_zero]⟩
  smul_mem' := fun c _ ⟨a, k, b⟩ => ⟨s5_cm (zsmulAddGroupHom c) a, k, by rw [smul_comm, b, smul_zero]⟩
theorem s5_im {q : ℕ} (P : s5D U q → Prop) : {x | P x}.ncard = {h | ∃ o, P ⟨h, o⟩}.ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact congrArg _ (Set.ext fun h => ⟨fun ⟨x, a, b⟩ => b ▸ ⟨x.2, a⟩, fun ⟨o, a⟩ => ⟨_, a, rfl⟩⟩)
variable {N q : ℕ} {χ : X.Au → ZMod N} (hχ : A.IsHomExtendedByZero (pure 0) χ)
include hχ
theorem s5_ac {v : SheetVertexData X} (vx : IsArtinSchreierVertex A v χ) (m : s ∈ A.J) (e : p • χ s = 0) (n : χ s ≠ 0) : IsInertiaFixingCharacter A χ s ∧ ∃ j, ¬ p ∣ j ∧ v.ShiftsReductionBy s j := by
  have st : ∀ s ∈ A.J, p • χ s = 0 → ∀ W ∈ v.P, s • W ∈ v.P := fun s m e W w => ⟨smul_mem_PP_of_mem_Fx_insert_Cs (mem_Fx_insert_Cs_iff.2 ⟨mem_Fx_iff_forall_apply_eq.1 (vx.2.1 m) _ rfl, s5_cs m⟩) w.1, by
    rw [s5_ev m (vx.2.2.1.2.2.1 s ⟨m, e⟩)]; exact w.2⟩
  obtain ⟨j, j1, j2⟩ := (vx.2.2.2.2.2 s m e).2 n
  refine ⟨⟨⟨fun t => (A.J.mul_mem_cancel_right (inv_mem m)).trans (A.J.mul_mem_cancel_left m), fun V => ⟨fun o => by simpa using (A.st _ o).2 _ (inv_mem m), fun o => (A.st _ o).2 _ m⟩⟩, ?_, s5_in hχ m⟩,
    j, j1, Set.ext fun W => ⟨?_, fun w => ⟨_, st s⁻¹ (inv_mem m) (by rw [← zpow_neg_one, additiveMap_zpow hχ m, smul_comm, e, smul_zero]) W w, smul_inv_smul s W⟩⟩, fun W w => ⟨?_, j2 W w⟩⟩
  · rw [res_eq_one_iff_fixes_Cs.2 (mem_Fx_iff_forall_apply_eq.2 (Set.forall_mem_range.2 (s5_cs m)))]
    exact one_mem _
  · rintro ⟨W, w, rfl⟩
    exact st s m e W w
  · rw [SheetVertexData.S, SheetVertexData.S, s5_ev m (mem_Fx_iff_forall_apply_eq.1 (vx.2.1 m) _ rfl), sub_self, norm_zero]
    exact one_pos
variable (le : A.IsCoveringWithSameCusps U) (hU : ∀ s, s ∈ U.J ↔ s ∈ A.J ∧ χ s = 0)
include hU
theorem conj_mem_level_group_iff_of_mem (m : g ∈ A.J) (s) : g⁻¹ * s * g ∈ U.J ↔ s ∈ U.J := by
  rw [hU, hU, A.J.mul_mem_cancel_right m, A.J.mul_mem_cancel_left (inv_mem m), show χ _ = χ s from congrFun (s5_in hχ m) s]
include le
theorem s5_rho : ∃ ρ : A.J →* Module.End ℤ (s5D U q), ∀ g x, (ρ g x).1 = cj RatModInt₂ g.1 x.1 :=
  ⟨⟨⟨fun g => (cj RatModInt₂ g.1).restrict fun x o => ⟨additiveMap_conjAction_of_smul_cusps (conj_mem_level_group_iff_of_mem hχ hU g.2) (fun V k => le.2.ge ((A.st V (le.2.le k)).2 _ g.2)) o.1, o.2.imp fun k e => by rw [← map_nsmul, e, map_zero]⟩,
    LinearMap.ext fun x => Subtype.ext (funext fun s => congrArg x.1 (by simp))⟩, fun a b => LinearMap.ext fun x => Subtype.ext (funext fun s => congrArg x.1 (by simp [mul_assoc]))⟩, fun _ _ => rfl⟩
theorem s5_lev (hq : q.Prime) (nd : ¬ q ∣ N) {o : X.Au} (om : o ∈ A.J) (o1 : χ o = 1) {d : ℕ} (hd : d ∣ N) (lB : A.IsCoveringWithSameCusps B) (hB : ∀ s, s ∈ B.J ↔ s ∈ A.J ∧ ZMod.castHom hd (ZMod d) (χ s) = 0) :
    {h : X.Au → RatModInt₂ | U.IsHomExtendedByZero (pure 0) h ∧ q • h = 0 ∧ cj RatModInt₂ (o ^ d) h = h}.ncard = {h : X.Au → RatModInt₂ | B.IsHomExtendedByZero (pure 0) h ∧ q • h = 0}.ncard := by
  classical
  have ub : U.J ≤ B.J := fun s m => (hB s).2 ⟨((hU s).1 m).1, by rw [((hU s).1 m).2, map_zero]⟩
  have ob : o ^ d ∈ B.J := (hB _).2 ⟨pow_mem om d, by rw [additiveMap_pow hχ om, o1, map_nsmul]; simp⟩
  obtain ⟨a, b, ab⟩ := Nat.isCoprime_iff_coprime.2 (hq.coprime_iff_not_dvd.2 nd)
  have aq : (a : ZMod N) * q = 1 := by simpa using congrArg (Int.cast : ℤ → ZMod N) ab
  refine (Set.ncard_congr (fun h _ => U.J.carrier.indicator h) (fun h k => ?_) (fun h h' k k' e => funext fun s => ?_) fun x k => ?_).symm
  · obtain ⟨a1, -, a2, a3⟩ := additiveMap_pure_zero_iff.1 k.1
    have i : ∀ s ∈ U.J, U.J.carrier.indicator h s = h s := fun s m => Set.indicator_of_mem m h
    refine ⟨additiveMap_pure_zero_iff.2 ⟨fun s m s' m' => by rw [i _ (mul_mem m m'), i s m, i s' m', a1 s (ub m) s' (ub m')], fun s m => Set.indicator_of_notMem m h, s5_gm a2 fun s e => Set.indicator_apply_eq_zero.2 fun _ => e,
      fun V v n s m e => (i s m).trans (a3 V v (fun c => n (le.2.ge (lB.2.le c))) s (ub m) e)⟩, funext fun s => ?_, funext fun s => if_congr (conj_mem_level_group_iff_of_mem hχ hU (pow_mem om d) s) (congrFun (s5_in k.1 ob) s) rfl⟩
    rw [Pi.smul_apply, Set.indicator_apply]
    split_ifs
    · exact congrFun k.2 s
    · simp
  · by_cases m : s ∈ B.J
    · have u : s ^ N ∈ U.J.carrier := (hU _).2 ⟨pow_mem (lB.1.1 m) N, by rw [additiveMap_pow hχ (lB.1.1 m)]; simp⟩
      have := congrFun e (s ^ N)
      rw [Set.indicator_of_mem u, Set.indicator_of_mem u, additiveMap_pow k.1 m, additiveMap_pow k'.1 m] at this
      rw [← one_zsmul (h s), ← one_zsmul (h' s), ← ab, add_smul, add_smul, mul_smul, mul_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, natCast_zsmul, natCast_zsmul, this,
        show q • h s = q • h' s from congrFun (k.2.trans k'.2.symm) s]
    · rw [k.1.2.1 s m, k'.1.2.1 s m]
  · let Z : Subgroup X.Au :=
      { carrier := {g | ∀ s, x (g⁻¹ * s * g) = x s}
        one_mem' := by simp
        mul_mem' := fun {a b} i j s => (congrArg x (by group)).trans ((j _).trans (i s))
        inv_mem' := fun {a} i s => (i _).symm.trans (congrArg x (by group)) }
    have wm : ∀ c : ℤ, ((o ^ d) ^ a) ^ c ∈ A.J := fun c => zpow_mem (zpow_mem (pow_mem om d) a) c
    have wc : ∀ c : ℤ, χ (((o ^ d) ^ a) ^ c) = c * (a * d) := fun c => by rw [← zpow_mul, additiveMap_zpow hχ (pow_mem om d), additiveMap_pow hχ om, o1]; simp [mul_left_comm, mul_assoc]
    obtain ⟨l, l1, l2, l3, l4⟩ := s5_ext U.J B.J x k.1.1 ((o ^ d) ^ a) q k.2.1 (fun c s m => ⟨(conj_mem_level_group_iff_of_mem hχ hU (wm c) s).2 m, Z.zpow_mem (Z.zpow_mem (congrFun k.2.2) a) c s⟩)
      (fun c m => (hU _).2 ⟨wm c, by
        have := ((hU _).1 m).2
        rw [wc] at this ⊢
        push_cast at this
        linear_combination a * this - c * (a * d) * aq⟩) fun s m => by
      obtain ⟨m1, m2⟩ := (hB s).1 m
      obtain ⟨z, e⟩ := ZMod.intCast_surjective (χ s)
      rw [← e, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at m2
      obtain ⟨c, rfl⟩ := m2
      refine ⟨c, (hU _).2 ⟨mul_mem (inv_mem (wm _)) m1, ?_⟩⟩
      rw [additiveMap_inv_mul hχ (wm _) m1, wc, ← e]
      push_cast
      linear_combination -(c * d) * aq
    obtain ⟨-, x1, x2, x3⟩ := additiveMap_pure_zero_iff.1 k.1
    refine ⟨l, ⟨additiveMap_pure_zero_iff.2 ⟨l1, l2, s5_gm (s5_gi (curveGroup_mem_near_one U) x2) fun s e => (l3 s (ub e.1) e.1).trans e.2, fun V v n s m e => ?_⟩, l4⟩, funext fun s => ?_⟩
    · have u := le.1.2.2 V v (fun c => n (lB.2.ge c)) s (lB.1.1 m) e
      exact (l3 s m u).trans (x3 V v (fun c => n (lB.2.ge (le.2.le c))) s u e)
    · by_cases m : s ∈ U.J
      · exact (Set.indicator_of_mem m l).trans (l3 s (ub m) m)
      · exact (Set.indicator_of_notMem m l).trans (x1 s m).symm
omit hχ le hU
theorem s5_sh {T : Type} [AddCommGroup T] {u : Module.End ℤ T} {n : ℤ} {h : ℤ → T} (e : ∀ a, h (a + n) = u (h a)) (f : ℤ[X]) (a : ℤ) :
    aeval (R := ℤ) (A := Module.End ℤ (ℤ → T)) (LinearMap.funLeft ℤ T (· + (1 : ℤ))) f h (a + n) = u (aeval (R := ℤ) (A := Module.End ℤ (ℤ → T)) (LinearMap.funLeft ℤ T (· + (1 : ℤ))) f h a) := by
  have b1 := s5_int (O := LinearMap.funLeft ℤ T (· + (1 : ℤ))) (σ := LinearMap.funLeft ℤ T (· + (1 : ℤ))) (LinearMap.funLeft ℤ T (· + n)).toAddMonoidHom (fun x => funext fun a => congrArg x (add_right_comm a n 1)) f h
  have b2 := s5_int (O := LinearMap.funLeft ℤ T (· + (1 : ℤ))) (σ := LinearMap.funLeft ℤ T (· + (1 : ℤ))) (u.toAddMonoidHom.compLeft ℤ) (fun _ => rfl) f h
  rw [show (LinearMap.funLeft ℤ T (· + n)).toAddMonoidHom h = u.toAddMonoidHom.compLeft ℤ h from funext e, ← b2] at b1
  exact congrFun b1 a
end ProPGrothendieck.CurvesOverTowers

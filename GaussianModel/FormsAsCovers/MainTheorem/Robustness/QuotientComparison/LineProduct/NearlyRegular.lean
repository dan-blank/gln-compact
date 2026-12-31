import GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.RelationRestriction
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Modules.KoszulProducts

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Link

open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology RamanujanBound Finset Tests.Filtration
open Summit.Model Summit.Model.Over
open scoped ENNReal

noncomputable section

theorem arc_inter {L : ℕ+} {w : ℝ × ℝ} {t : ℝ} (l : w.1 + w.2 + 2 * t ≤ L) (p : 0 ≤ t) : arc L (w + (0, t)) ∩ arc L (w + (t, 0)) = arc L w := by
  refine le_antisymm ?_ (le_inf (arc_mono (by simp [Prod.le_def, p])) (arc_mono (by simp [Prod.le_def, p])))
  rintro q ⟨⟨n, a, b⟩, m, c, e⟩
  dsimp at a b c e
  have : n < m + 1 := by rify; exact lt_of_mul_lt_mul_right (a := (L : ℝ)) (by linarith) (by positivity)
  exact ⟨n, by linarith, by grw [Int.lt_add_one_iff.1 this]; linarith⟩

theorem arc_union {L : ℕ+} {w : ℝ × ℝ} {t : ℝ} (l : 0 ≤ w.1 + w.2) : arc L (w + (t, t)) ⊆ arc L (w + (t, 0)) ∪ arc L (w + (0, t)) := fun q ⟨n, a, b⟩ =>
  (lt_or_ge (q + n * L : ℝ) w.2).imp (fun h => ⟨n, a, by simpa⟩) fun h => ⟨n, by dsimp; linarith, b⟩

variable {P : Type} [Divisors P] {d k : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}

abbrev rowKoszulLength (M : Y.Mod H) (x : Fin k → Subring.center Y.Ring) (g a : Deg H) : ℝ≥0∞ := kos Rk M (Y.all.cen g <| x ·) g a

theorem differential_apply {M : Y.Mod H} {x : Fin k → Subring.center Y.Ring} {g a : Deg H} (v U) :
    differential M (Y.all.cen g <| x ·) g a v U = ∑ i ∈ U, Koszul.sign i U • Over.mul M _ (a + #U • g) (x i) (v (U.erase i)) := by
  simp only [block_apply, Koszul.coef, AddSubmonoidClass.coe_finsetSum, map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine sum_comm.trans (sum_congr rfl fun i m => (Fintype.sum_eq_single (U.erase i) fun T n => by simp [n.symm]).trans ?_)
  rw [ite_eq_left rfl, Over.mul, show a + #U • g - (a + #(U.erase i) • g) = g by rw [← card_erase_add_one m]; module, AddSubgroupClass.coe_zsmul, map_zsmul]; rfl

theorem mem_erase {s} {g a : Deg H} (h : s ∈ Y.all.sec g) {U : Finset (Fin k)} {i} (m : i ∈ U) : s ∈ Y.all.sec ↑(a + #U • g - (a + #(U.erase i) • g)) := by
  rwa [show a + #U • g - (a + #(U.erase i) • g) = g by rw [← card_erase_add_one m]; module]

variable (Y) in
def raise : X.toLine.Extends Y.change Y.line.change :=
  ⟨emb Y.F (Line.rational Y.K Y.F ℚ).G, (Line.rational Y.K Y.F ℚ).const, fun s => ((Line.rational X.k X.F ℚ).lift_hom_emb _ Y.change s).symm⟩

def raised (x : Subring.center Y.Ring) : Subring.center Y.line.Ring := ⟨(raise Y).ring x, (raise Y).central x⟩

variable (Y) in
def oddConst : Y.K →+* ℕ → UltraPower Y.K late := (Pi.constRingHom ..).comp ((UltraPower.diag late).toRingHom.comp od)

def onRow (M : Y.Mod H) (a : Deg H) : Y.K →+* Module.End Y.Cᵐᵒᵖ (M.obj a) :=
  .mk' ⟨⟨fun c => (Over.mul M a a (Y.const (oddConst Y c))).hom, by rw [map_one, map_one, Over.mul, sub_self, of_one, M.act_one]; rfl⟩, fun c e => LinearMap.ext fun v => by
    simp only [map_mul]; exact (mul_mul (const_mem_sub ..) (const_mem_sub ..) v).symm⟩ fun c e =>
    .trans (congrArg (Over.mul M a a · |>.hom) (by simp only [map_add])) (mul_add_hom (const_mem_sub (oddConst Y c) a) (const_mem_sub (oddConst Y e) a))

theorem ShiftRepresentation.exact (T : ShiftRepresentation Y) {Λ V : Type} [Ring Λ] [AddCommGroup V] [Module Λ V] (ρ : Y.K →+* Module.End Λ V) {L : ℕ+} {w : ℝ × ℝ} {t : ℚ} (p : 0 ≤ (t : ℝ)) (low : 0 ≤ w.1 + w.2)
    (high : w.1 + w.2 + 4 * t ≤ L) : letI On w v := ρ (T.cut (arc L w)) v = v; letI u : ℝ × ℝ := (t, t)
    (∀ a b, On (w + u) a → On (w + u) b → ρ (T.op (-t)) b = ρ (T.op t) a → ∃ v, On w v ∧ ρ (T.op (-t)) v = a ∧ ρ (T.op t) v = b) ∧
      ∀ v, On (w + u + u) v → ∃ a b, On (w + u) a ∧ On (w + u) b ∧ ρ (T.op (-t)) b + ρ (T.op t) a = v := by
  beta_reduce
  have mul (a b v) : ρ a (ρ b v) = ρ (a * b) v := by simp
  have inv (t v) : ρ (T.op t) (ρ (T.op (-t)) v) = v := by rw [mul, ← T.op.map_add_eq_mul]; simp
  have move {w w' v} (h : ρ (T.cut (arc L w)) v = v) (t : ℚ) (e : w + (-(t : ℝ), (t : ℝ)) = w') : ρ (T.cut (arc L w')) (ρ (T.op t) v) = ρ (T.op t) v := by
    rw [mul, ← e, ← arc_shift, ← T.op_cut, ← mul, h]
  refine ⟨fun a b x y e => ⟨ρ (T.op t) a, ?_, by simpa using inv (-t) a, by rw [← e, inv]⟩, fun v h => ?_⟩
  · rw [← arc_inter (t := 2 * t) (by linarith) (by positivity), ← T.cut_mul, ← mul, ← e, move y _ (by ext <;> simp; ring), e, move x _ (by ext <;> simp; ring)]
  let A := arc L (w + (2 * (t : ℝ), 0)); let B := arc L (w + (2 * (t : ℝ), 2 * (t : ℝ)))
  refine ⟨ρ (T.op (-t)) (ρ (T.cut (B \ A)) v), ρ (T.op t) (ρ (T.cut (B ∩ A)) v), move (w := w + (0, 2 * (t : ℝ))) ?_ _ (by ext <;> simp; ring),
    move (w := w + (2 * (t : ℝ), 0)) ?_ _ (by ext <;> simp; ring), ?_⟩
  · rw [mul, T.cut_mul, Set.inter_eq_right.2 (Set.sdiff_subset_iff.2 (arc_union low))]
  · rw [mul, T.cut_mul, Set.inter_eq_right.2 Set.inter_subset_right]
  have := inv (-t); rw [neg_neg] at this
  rw [inv, this, ← LinearMap.add_apply, ← map_add]
  refine .trans (congrArg (ρ · v) ((map_add T.diag ..).symm.trans (congrArg _ (funext fun q => ?_)))) h
  rw [show arc L (w + ((t : ℝ), (t : ℝ)) + ((t : ℝ), (t : ℝ))) = B by simp [B, add_assoc, two_mul]]
  by_cases a : q ∈ A <;> by_cases b : q ∈ B <;> simp [a, b]

namespace PolarisedCircleProduct

variable {H' : (convex (P × ℝ)).Convex} (T : PolarisedCircleProduct Y H H') {M : Y.Mod H} {a b g : Deg H'} {x : Subring.center Y.Ring}

theorem fn_raised : Y.fn x = T.fn (Y.line.fn (raised x)) := .trans (by rw [← fn_toEven, toEven_central]) (T.fn_ultraPower_map_emb x).symm

theorem raised_mem (l : ∀ x, g.1 (x.1, 0) ≤ g.1 x) (m : x.1 ∈ Y.all.sec (T.mid g)) : (raised x).1 ∈ Y.line.all.sec g := Y.line.sec_le l ((raise Y).mem_sec m)

theorem mem_row (t : tame M (T.mid a) = ⊤) {v} : v ∈ T.row M a ↔ onRow M (T.mid a) (T.cut (arc T.L (slopes a))) v = v :=
  (and_iff_right (t.ge trivial)).trans (Eq.congr_left (.trans (congrArg (apply M _ _ · v) T.fn_share.symm) (apply_fn (const_mem_sub (T.share a) _) (t.ge trivial))))

theorem incl_coord {t : ℚ} (l : ∀ x, t * x.2 ≤ (b - a).1 x) (v) :
    T.incl M b (Over.mul (T.long M) a b (Y.line.coord t) v) = Over.mul M _ _ (Y.const (oddConst Y (T.op t))) (T.incl M a v) := by
  refine T.incl_mul (Y.line.sec_le l (Y.line.coord_mem t)) (Y.sec_le (fun p => by simpa using l (p, 0)) (Y.const_mem_sec _)) ?_ v
  have : Y.line.fn (Y.line.coord t) = Y.line.embed ((Line.rational Y.K Y.F ℚ).x t) := congrArg (UltraPower.mk late) <| funext fun n => (Y.line.coord_rat t n).trans <|
    congrArg (UltraPower.diag late) (show ((Line.rational X.k X.F ℚ).lift _ Y.change).hom (Line.Rational.x _ t * emb X.F _ ((X.chart n).x 0)) = _ by simp)
  rw [this, T.fn_embed, T.new]
  exact congrArg (UltraPower.mk late) (funext fun _ => (emb_mk _).trans (congrArg _ (funext fun _ => map_oddEmbedding ..)))

variable (Y) in
def ends (t : ℚ) : Fin 2 → Subring.center Y.line.Ring := fun i => ⟨Y.line.coord (![-t, t] i : ℚ), Subring.mem_center_iff.2 (Y.line.commute_coord _ · |>.symm)⟩

theorem koszulDefect_ends_eq_zero {t : ℚ} (p : 0 ≤ (t : ℝ)) (e : ∀ x, g.1 x = t * |x.2|) (h : tame M (T.mid a) = ⊤) (c : IsConvex a.1) (high : (slopes a).1 + (slopes a).2 + 4 * t ≤ T.L) :
    rowKoszulLength (T.long M) (ends Y t) g a = 0 := by
  have low : 0 ≤ (slopes a).1 + (slopes a).2 := by rw [(hasSlopes_of_convex c).eq]; linarith [(Line.hasEnds c).le]
  have same (a) : T.mid (a + g) = T.mid a := Subtype.ext (funext fun p => by simp [e])
  have up (a) : slopes (a + g) = slopes a + ((t : ℝ), (t : ℝ)) := by rw [map_add, (HasSlopes.of_eq (w := (t, t)) 0 fun _ _ z => by simp [e, abs_of_pos z, mul_comm] : HasSlopes g.1 _).eq]
  have act (a i v) : T.incl M (a + g) ((T.long M).act a (a + g) (Y.line.all.cen g (ends Y t i)) v) = Over.mul M _ _ (Y.const (oddConst Y (T.op (![-t, t] i)))) (T.incl M a v) := by
    rw [← T.incl_coord, Over.mul, add_sub_cancel_left]; rfl
    rw [add_sub_cancel_left]; intro x; fin_cases i <;> simp [e] <;> nlinarith [le_abs_self x.2, neg_le_abs x.2]
  have key {b c} (x : b = T.mid a) (y : c = b) : letI m a b t := Over.mul M a b (Y.const (oddConst Y (T.op t))); letI On a w v := onRow M a (T.cut (arc T.L (slopes w))) v = v
      (∀ v, m (T.mid a) b (-t) v = 0 → v = 0) ∧ (∀ u u', On b (a + g) u → On b (a + g) u' → m b c (-t) u' = m b c t u → ∃ v, On _ a v ∧ m (T.mid a) b (-t) v = u ∧ m _ b t v = u') ∧
      ∀ v, On c (a + g + g) v → ∃ u u', On b (a + g) u ∧ On b (a + g) u' ∧ m b c (-t) u' + m b c t u = v := by
    subst y x; simp only [up]
    exact ⟨(injective_iff_map_eq_zero _).1 ((Module.End.isUnit_iff _).1 ((T.op.val_isUnit (-t)).map (onRow M _))).1, T.exact (onRow M _) p low high⟩
  obtain ⟨x, y, z⟩ := key (same a) (same (a + g))
  have h₁ : tame M (T.mid (a + g)) = ⊤ := by rwa [same]
  have h₂ : tame M (T.mid (a + g + g)) = ⊤ := by rwa [same]
  rw [rowKoszulLength, ← FinVec.etaExpand_eq (Y.line.all.cen g <| ends Y t ·)]
  refine kos_pair Rk (of_mem ..) (of_mem ..) rfl rfl (fun v k => T.incl_injective (x _ ((act a 0 v).symm.trans (congrArg _ k)))) (fun u u' k => ?_) fun v => ?_
  · obtain ⟨v, m, i, j⟩ := y _ _ ((T.mem_row h₁).1 u.2) ((T.mem_row h₁).1 u'.2) ((act _ 0 u').symm.trans ((congrArg _ k).trans (act _ 1 u)))
    exact ⟨⟨v, (T.mem_row h).2 m⟩, T.incl_injective ((act a 0 _).trans i), T.incl_injective ((act a 1 _).trans j)⟩
  obtain ⟨u, u', m, m', k⟩ := z _ ((T.mem_row h₂).1 v.2)
  exact ⟨⟨u, (T.mem_row h₁).2 m⟩, ⟨u', (T.mem_row h₁).2 m'⟩, T.incl_injective ((congrArg₂ (· + ·) (act _ 0 _) (act _ 1 _)).trans k)⟩

theorem koszulDefect_raised_le {x : Fin k → Subring.center Y.Ring} (m : ∀ i, (x i).1 ∈ Y.all.sec (T.mid g)) (e : ∀ x, g.1 (x.1, 0) = g.1 x) (h : ∀ n : ℕ, tame M (T.mid (a + n • g)) = ⊤) :
    rowKoszulLength (T.long M) (raised <| x ·) g a ≤ rowKoszulLength M x (T.mid g) (T.mid a) := by
  have up (n : ℕ) : T.share (a + n • g) = T.share a := by
    unfold share; rw [map_add, map_nsmul, (HasSlopes.of_eq (w := 0) (g.1 ⟨·, 0⟩) fun p υ _ => by simp [← e (p, υ), ← e (p, -υ)] : HasSlopes g.1 _).eq, smul_zero, add_zero]
  let j : _ →ₗ[Y.Cᵐᵒᵖ] ∀ U : Finset (Fin k), M.obj (T.mid a + #U • T.mid g) := .piMap fun U => T.incl M (a + #U • g)
  have comm v : j (differential (T.long M) (Y.line.all.cen g <| raised <| x ·) g a v) = differential M (Y.all.cen (T.mid g) <| x ·) _ _ (j v) := funext fun U => by
    refine (congrArg (T.incl M _) (differential_apply v U)).trans ((map_sum ..).trans (.trans (sum_congr rfl fun i o => ?_) (differential_apply (j v) U).symm))
    exact (map_zsmul ..).trans (congrArg _ (T.incl_mul (mem_erase (T.raised_mem (e · |>.le) (m i)) o) (mem_erase (a := T.mid a) (m i) o) T.fn_raised _))
  refine gauge_le Rk j fun v (z : _ = _) => ⟨(comm v).symm.trans ((congrArg j z).trans j.map_zero), fun ⟨w, o⟩ => ?_⟩
  choose u f using fun U : Finset (Fin k) => (T.range_incl (h #U)).ge ⟨w U, rfl⟩
  simp only [up] at f
  refine ⟨u, funext fun U => T.incl_injective ((congrFun (comm u) U).trans (.trans ?_ ((T.mem_row (h #U)).1 (v U).2)))⟩
  change _ = Over.mul M _ _ (Y.const (T.share (a + #U • g))) (j v U)
  rw [up, ← o, differential_apply, differential_apply, map_sum]
  refine sum_congr rfl fun i o => .trans (congrArg _ ((congrArg _ (f _)).trans ?_)) (map_zsmul ..).symm
  exact (mul_mul (const_mem_sub ..) (mem_erase (a := T.mid a) (m i) o) _).trans (.trans (by rw [Subring.mem_center_iff.1 (x i).2]) (mul_mul (mem_erase (m i) o) (const_mem_sub ..) _).symm)

end PolarisedCircleProduct

theorem block_turn {M : Y.Mod H} {α : Type} [Fintype α] (a : α → Deg H) (x v j) : inverseRegroupMap M _ (block (turn M) a a x v j) = block M a a x (inverseRegroupMap M _ <| v ·) j := by
  rw [block_apply, block_apply]; exact map_sum (inverseRegroupMap M _).toAddMonoidHom ..

theorem kos_turn {M : Y.Mod H} {z : Fin k → _} {g a} : kos Rk (turn M) z g a ≤ kos Rk M z g a := by
  let j : (∀ T : Finset (Fin k), (turn M).obj (a + #T • g)) →ₛₗ[(MulSemiringAction.toRingHom 𝔖 Y.C regroup⁻¹).op] ∀ T : Finset (Fin k), M.obj (a + #T • g) :=
    ⟨⟨fun v T => inverseRegroupMap M _ (v T), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have e v : j (differential (turn M) z g a v) = differential M z g a (j v) := funext fun U => 
    block_turn (fun T : Finset (Fin k) => a + #T • g) (fun U T => (Koszul.coef z U T).1) v U
  have i : Function.Bijective j := Function.bijective_id
  clear_value j
  unfold kos; generalize differential (turn M) z g a = D, differential M z g a = E at e
  exact Rk_le_semilinear j fun v (z : D v = 0) => ⟨by rw [LinearMap.mem_ker, ← e, z, j.map_zero], fun h => (i.2.exists.1 h).imp fun w h => i.1 ((e w).trans h)⟩

end

end FormsAsCovers.Summit.Robustness.Link

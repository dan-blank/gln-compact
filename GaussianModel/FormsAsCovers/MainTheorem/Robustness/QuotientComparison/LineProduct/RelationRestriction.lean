import GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.Module
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.Defs

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Link

open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology RamanujanBound Set Tests.Filtration Covers
open Summit.Model Summit.Model.Over
open Transport (ground)

noncomputable section

theorem Rk_le_semilinear {K A B : Type} [OpField K] [AddCommGroup A] [Module Kᵐᵒᵖ A] [AddCommGroup B] [Module Kᵐᵒᵖ B] {g : 𝔖} (j : A →ₛₗ[(MulSemiringAction.toRingHom 𝔖 K g).op] B)
    {U V : Submodule Kᵐᵒᵖ A} {U' V' : Submodule Kᵐᵒᵖ B} (h : ∀ x ∈ U, j x ∈ U' ∧ (j x ∈ V' → x ∈ V)) : Rk U V ≤ Rk U' V' := by
  let B' := (ModuleCat.restrictScalars (MulSemiringAction.toRingHom 𝔖 K g).op).obj (.of _ B)
  let j' : A →ₗ[Kᵐᵒᵖ] B' := ⟨⟨j, j.map_add⟩, j.map_smulₛₗ⟩
  let e : B' →ₛₗ[(MulSemiringAction.toRingHom 𝔖 K g).op] B := ⟨⟨id, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  rw [Free.Rk_transport (M := B') (N := B) (MulSemiringAction.toRingEquiv 𝔖 K g) (.refl _) (fun _ _ => rfl) (X := U'.comap e) (Y := V'.comap e) (X' := U') (Y' := V') (fun _ => .rfl) fun _ => .rfl]
  grw [← Rk.mono_left (Submodule.map_le_iff_le_comap.2 fun x m => (h x m).1 : U.map j' ≤ U'.comap e), Rk.map_left, ← Rk.self_inf U (.comap ..)]
  exact Rk.anti_right fun x m => (h x m.1).2 m.2

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {r θ δ : ℝ}

section

variable (M : Y.Mod H) {a b : Deg H} {s : Y.Ring}

def turn : Y.Mod H := M.map (ModuleCat.restrictScalars (MulSemiringAction.toRingHom 𝔖 Y.C regroup⁻¹).op)

def inverseRegroupMap (a) : (turn M).obj a →ₛₗ[(MulSemiringAction.toRingHom 𝔖 Y.C regroup⁻¹).op] M.obj a := ⟨⟨id, fun _ _ => rfl⟩, fun _ _ => rfl⟩

variable {M}

theorem Rk_turn {U V : Submodule Y.Cᵐᵒᵖ ((turn M).obj a)} (U' V') (u : ∀ x, inverseRegroupMap M a x ∈ U' ↔ x ∈ U := by exact fun _ => .rfl) (v : ∀ x, inverseRegroupMap M a x ∈ V' ↔ x ∈ V := by exact fun _ => .rfl) :
    Rk U V = Rk (A := Y.C) U' V' := (Free.Rk_transport (M := (turn M).obj a) (N := M.obj a) (MulSemiringAction.toRingEquiv 𝔖 Y.C regroup⁻¹) (.refl _) (fun _ _ => rfl) u v).symm

@[simp] theorem dim_turn : dim (turn M) a = dim M a := congrArg ENNReal.toReal (Rk_turn (M := M) (a := a) (U := ⊤) (V := ⊥) ⊤ ⊥)

@[simp] theorem reach_turn : Model.reach (turn M) a b s = Model.reach M a b s :=
  congrArg ENNReal.toReal (Rk_turn (U := (Over.mul (turn M) a b s).hom.range) (V := ⊥) (Over.mul M a b s).hom.range ⊥)

@[simp] theorem loss_turn : Over.loss (turn M) a b s = Over.loss M a b s :=
  congrArg₂ (·.toReal + ·.toReal) (Rk_turn (U := (Over.mul (turn M) a b s).hom.ker) (V := ⊥) (Over.mul M a b s).hom.ker ⊥)
    (Rk_turn (V := (Over.mul (turn M) a b s).hom.range) (U := ⊤) ⊤ (Over.mul M a b s).hom.range)

@[simp] theorem blockRank_turn {α β : Type} [Fintype α] (a : α → Deg H) (b : β → Deg H) (x) : blockRank (turn M) a b x = blockRank M a b x := by
  refine congrArg ENNReal.toReal (Free.Rk_transport (M := ∀ j, (turn M).obj (b j)) (N := ∀ j, M.obj (b j)) (MulSemiringAction.toRingEquiv 𝔖 Y.C regroup⁻¹) (.refl _) (fun _ _ => rfl)
    (fun w => exists_congr fun v => Eq.congr_left (funext fun j => ?_)) fun _ => .rfl).symm
  exact (block_apply ..).trans (block_apply (M := turn M) a b x v j).symm

@[simp] theorem kernels_turn : Kernels (turn M) a b r ↔ Kernels M a b r := by simp only [Kernels, dim_turn, reach_turn]

theorem isOver_turn (f : Module.Finite Y.Cᵐᵒᵖ (M.obj a)) {n} (ι : M.obj a →ₗ[Y.Cᵐᵒᵖ] Fin n → Y.C) (i : Function.Injective ι)
    (e : ∀ c v, ι (Over.mul M a a (Y.const c) v) = ev (ev (UltraPower.mk late c)) • ι v) : IsLat Y.C ((turn M).obj a) ∧ IsOver (turn M) a := by
  let j : (turn M).obj a →ₗ[Y.Cᵐᵒᵖ] Fin n → Y.C := ⟨⟨fun v => regroup • ι v, fun u v => (congrArg _ (ι.map_add u v)).trans (smul_add ..)⟩, fun c v =>
    (congrArg (regroup • ·) (ι.map_smul (MulOpposite.op (regroup⁻¹ • c.unop)) v)).trans (funext fun k => (smul_mul' regroup (ι v k) _).trans (congrArg _ (smul_inv_smul regroup c.unop)))⟩
  replace i : Function.Injective j := (MulAction.injective regroup).comp i
  have : RingHomSurjective (MulSemiringAction.toRingHom 𝔖 Y.C regroup).op := ⟨fun c => ⟨.op (regroup⁻¹ • c.unop), by simp⟩⟩
  have : Module.Finite Y.Cᵐᵒᵖ ((turn M).obj a) := .of_surjective (σ := (MulSemiringAction.toRingHom 𝔖 Y.C regroup).op) (M := M.obj a)
    ⟨⟨id, fun _ _ => rfl⟩, fun c v => congrArg (MulOpposite.op · • v) (inv_smul_smul regroup c.unop).symm⟩ Function.surjective_id
  refine ⟨.of_injective j i, n, j, by simp [LinearMap.ker_eq_bot.2 i], fun c v => funext fun k => ?_⟩
  change regroup • ι (Over.mul M a a _ v) k = _ * regroup • _
  rw [e, Pi.smul_apply, smul_eq_mul, smul_mul', (regroup_smul _).1]

variable (p : Deg H) in
def Obeys (R : ∀ a, Submodule Y.Cᵐᵒᵖ (M.obj a)) (θ δ : ℝ) (a b : Deg H) (f : Y.Fn) : Prop := ∀ ⦃e σ q⦄, IsRatio p θ (b - a) e f σ q →
  Rk (((R a).comap (Over.mul M (a - e) a σ).hom).map (Over.mul M (a - e) b q).hom) (R b) ≤ .ofReal δ

theorem respects_iff {p R f} : Respects p (N := M) R θ δ a b f ↔ Obeys p R θ δ a b (ground Y f) := .rfl

theorem mul_total {M : ι → Y.Mod H} (v j) : Over.mul (total M) a b s v j = Over.mul (M j) a b s (v j) := by rw [Over.mul, GrMod.mk'_act (of_mem ..)]; rfl

end

namespace PolarisedCircleProduct

variable {H' : (convex (P × ℝ)).Convex} (T : PolarisedCircleProduct Y H H') {a b p : Deg H'} {s : Y.line.Ring}

abbrev times (M : Y.Mod H) : Y.line.Mod H' := turn (T.long M)

section

variable {M : Y.Mod H}

theorem isOver_times [IsLat Y.C (M.obj (T.mid a))] (h : IsOver M (T.mid a)) (t : tame M (T.mid a) = ⊤) : IsLat Y.line.C ((T.times M).obj a) ∧ IsOver (T.times M) a := by
  obtain ⟨n, ι, null, e⟩ := h
  refine isOver_turn (M := T.long M) (Module.Finite.iff_fg.2 (show (T.row M a).FG from (Submodule.range_subtype _).symm.trans (T.range_incl t) ▸ Submodule.fg_range _)) (ι ∘ₗ T.incl M a)
    ((LinearMap.ker_eq_bot.1 (le_bot_iff.1 (QuaternionForms.saturated_bot null))).comp T.incl_injective) fun c v => ?_
  exact (congrArg ι (T.incl_mul (const_mem_sub c a) (const_mem_sub (Y := Y) (ev <| c ·) _) (by rw [T.fn_const, ← fn_toEven]; exact congrArg _ (funext fun _ => map_ev ..)) v)).trans
    ((e _ _).trans (by rw [← ev_mk]; rfl))

theorem isPlain_times (h : IsPlain M) (t : ∀ a, tame M a = ⊤) : IsPlain (T.times M) :=
  have := h.space
  ⟨fun _ => (T.isOver_times (h.2 _) (t _)).1, fun _ => (T.isOver_times (h.2 _) (t _)).2⟩

theorem thick_times (big : X.IsBig H) (plain : IsPlain M) {l : Filter ι} [l.NeBot] (h : AreUniformlyThick l fun _ => M) : AreUniformlyThick l fun _ => T.times M := by
  simpa only [AreUniformlyThick, loss_turn] using T.thick_long big plain h

end

variable {M : ι → Y.Mod H} (R : ∀ a, Submodule Y.Cᵐᵒᵖ ((total M).obj a))

variable (M) in
def into (a : Deg H') : (total (T.times <| M ·)).obj a →ₛₗ[(MulSemiringAction.toRingHom 𝔖 Y.C regroup⁻¹).op] (total M).obj (T.mid a) :=
  ⟨⟨fun v j => T.incl (M j) a (v j), fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem into_mul (m : s ∈ Y.line.all.sec ↑(b - a)) {t} (k : t ∈ Y.all.sec ↑(T.mid b - T.mid a)) (e : Y.fn t = T.fn (Y.line.fn s)) (v) :
    T.into M b (Over.mul _ a b s v) = Over.mul (total M) _ _ t (T.into M a v) := funext fun j =>
  (congrArg (T.incl (M j) b) (mul_total v j)).trans ((T.incl_mul m k e (v j)).trans (mul_total (T.into M a v) j).symm)

def rel (a : Deg H') : Submodule Y.line.Cᵐᵒᵖ ((total (T.times <| M ·)).obj a) := (R (T.mid a)).comap (T.into M a)

variable {R}

theorem obeys_rel {f} (h : Obeys (T.mid p) R θ δ (T.mid a) (T.mid b) (T.fn f)) : Obeys p (T.rel R) θ δ a b f := fun e σ q r => by
  obtain ⟨⟨σ', m, x : Y.fn σ' = _⟩, q', k, y : Y.fn q' = _⟩ := And.intro (T.fn_mem r.den) (T.fn_mem r.num)
  have := h (e := T.mid e) ⟨Line.isConvex_middle r.convex, Line.isConvex_middle r.narrow, m, k, by rw [x, T.norm_fn]; exact r.rank,
    by rw [x, y, ← map_mul, ← map_sub, T.norm_fn]; exact r.near⟩
  rw [Rk.map_left, ← map_sub] at this
  grw [Rk.map_left, ← this]
  refine Rk_le_semilinear (T.into M (a - e)) fun v o => ?_
  rw [Submodule.mem_comap, Submodule.mem_comap, ← T.into_mul (by simpa using r.den) (by simpa using m) x,
    ← T.into_mul (by rw [← sub_add]; exact r.num) (by rw [map_sub, ← sub_add]; exact k) y]
  exact ⟨o, id⟩

end PolarisedCircleProduct

end

end FormsAsCovers.Summit.Robustness.Link

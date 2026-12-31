import GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Modules

noncomputable section

namespace FormsAsCovers.Summit.Weak
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound RamanujanBound.Axes Filter Topology Model Matrix Finset Tests.Filtration
open scoped ENNReal

section
variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} {a : G} [Ring R]
  {M : GrMod 𝒜 (ModuleCat.{0} R)}

theorem exists_glue (h : ∀ n : ℕ, 𝔸.Good M (a + n • 𝔸.h)) (w : Fin (r + 1) → M.obj (a + 𝔸.h)) (k : ∀ i j c, M.act _ c (𝔸.x j) (w i) = M.act _ c (𝔸.x i) (w j)) :
    ∃ v, ∀ i, M.act a _ (𝔸.x i) v = w i := by
  have e := good_iff_exact.1 h 0
  rw [zero_smul, add_zero] at e
  obtain ⟨v, q⟩ := (e fun T => if #T = 1 then ∑ j ∈ T, M.act _ _ 1 (w j) else 0).1 <| funext fun U => (koszul_apply ..).trans <| by
    have val (T : Finset _) i c : M.act (a + #T • 𝔸.h) c (𝔸.x i) (if #T = 1 then ∑ j ∈ T, M.act _ _ 1 (w j) else 0) = if #T = 1 then ∑ j ∈ T, M.act _ c (𝔸.x i) (w j) else 0 := by
      split_ifs with o
      exacts [(map_sum ..).trans (sum_congr rfl fun j _ => by rw [← ModuleCat.comp_apply, one_comp_act _ (by simp [o])]), map_zero _]
    simp only [val, Pi.zero_apply]
    generalize a + #U • 𝔸.h = c
    by_cases o : #U = 2; swap
    · exact sum_eq_zero fun i m => by simp [show ¬#(U.erase i) = 1 by grind]
    obtain ⟨i, j, n, rfl⟩ := card_eq_two.1 o
    rw [sum_pair n, erase_insert (by simpa), show ({i, j} : Finset _).erase j = {i} by grind]
    obtain l | l := n.lt_or_gt <;> simp [Koszul.sign, prod_pair n, l, l.not_gt, k i j]
  refine ⟨M.act _ a 1 (v ∅), fun i => ?_⟩
  have := congr(M.act _ (a + 𝔸.h) 1 ($q {i}))
  dsimp only at this
  rw [koszul_apply, sum_singleton, erase_singleton, ite_eq_left (card_singleton i), sum_singleton, show Koszul.sign i {i} = 1 by simp [Koszul.sign], one_smul,
    ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, one_comp_act _ (by simp), M.act_one, M.act_comp (by simpa using 𝔸.mem i), one_mul] at this
  rwa [← ModuleCat.comp_apply, one_comp_act _ (by simp)]

end

variable {P K ι : Type} [Divisors P] [OpField K] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {n : Deg H → ℕ} {a b c e u : Deg H} {s t : Y.Ring}

local notation "𝐡" => Tests.Space.polar H

theorem eventually_convex (a : Deg H) : ∀ᶠ k : ℕ in atTop, IsConvex (a + k • 𝐡).1 :=
  let ⟨c, p, _⟩ := a.2
  (tendsto_natCast_atTop_atTop.eventually_ge_atTop c).mono fun k l => isConvex_add (a := c • 𝐡 + a) p (sub_nonneg.2 l) (by module)

theorem descend {p : Deg H → Prop} (base : ∀ a : Deg H, IsConvex a.1 → p a) (step : ∀ a, p (a + 𝐡) → p a) (a) : p a := by
  obtain ⟨k, c⟩ := (eventually_convex a).exists
  replace c := base _ c
  induction k with
  | zero => simpa using c
  | succ k ih => exact ih (step _ (by rwa [add_assoc, ← succ_nsmul]))

variable (Y K n) in
structure Cone where
  act (a b : Deg H) : Y.Ring → Matrix (Fin (n b)) (Fin (n a)) K
  add {a b : Deg H} {s t : Y.Ring} : IsConvex a.1 → IsConvex b.1 → s ∈ Y.all.sec ↑(b - a) → t ∈ Y.all.sec ↑(b - a) → act a b (s + t) = act a b s + act a b t
  mul {a b c : Deg H} {s t : Y.Ring} : IsConvex a.1 → IsConvex b.1 → IsConvex c.1 → s ∈ Y.all.sec ↑(b - a) → t ∈ Y.all.sec ↑(c - b) → act b c t * act a b s = act a c (t * s)

def Rows.cone {G : Degrees H} (R : Rows K G n Y.all.sec) (g : G u) : Cone K Y (n <| · + u) :=
  ⟨fun a b => R.act (a + u) (b + u), fun _ _ m k => R.add (Model.Over.mem_shift m u) (Model.Over.mem_shift k u),
    fun _ q _ m k => R.mul (add_comm u _ ▸ G.add g q) (Model.Over.mem_shift m u) (Model.Over.mem_shift k u)⟩

namespace Cone
variable (R : Cone K Y n)

local instance {p : Prop} {V : Type} [AddCommGroup V] : AddCommGroup (p → V) := (Equiv.arrowCongr Equiv.plift.symm (.refl V)).addCommGroup

local instance {p : Prop} {V : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] : Module Kᵐᵒᵖ (p → V) :=
  letI : SMul Kᵐᵒᵖ (p → V) := ⟨fun r f h => r • f h⟩
  .ofMinimalAxioms (fun r f g => funext fun h => smul_add r (f h) (g h)) (fun r s f => funext fun h => add_smul r s (f h)) (fun r s f => funext fun h => mul_smul r s (f h))
    fun f => funext fun h => one_smul _ (f h)

def row (a : Deg H) : Submodule Kᵐᵒᵖ (∀ (b : Deg H) (s : Y.Ring), IsConvex b.1 → s ∈ Y.all.sec ↑(b - a) → Fin (n b) → K) where
  carrier := {f | (∀ b s t p m k, f b (s + t) p (add_mem m k) = f b s p m + f b t p k) ∧
    ∀ (b c : Deg H) s t p q m (k : t ∈ Y.all.sec ↑(c - b)), R.act b c t *ᵥ f b s p m = f c (t * s) q (Y.all.mul_mem_sub m k)}
  zero_mem' := ⟨fun _ _ _ _ _ _ => (add_zero _).symm, fun _ _ _ _ _ _ _ _ => mulVec_zero _⟩
  add_mem' x y := ⟨fun b s t p m k => (congrArg₂ (· + ·) (x.1 b s t p m k) (y.1 b s t p m k)).trans (add_add_add_comm ..),
    fun b c s t p q m k => (mulVec_add ..).trans (congrArg₂ (· + ·) (x.2 b c s t p q m k) (y.2 b c s t p q m k))⟩
  smul_mem' r _ x := ⟨fun b s t p m k => (congrArg (r • ·) (x.1 b s t p m k)).trans (smul_add ..),
    fun b c s t p q m k => ((Mx.lin (R.act b c t)).map_smul ..).trans (congrArg (r • ·) (x.2 b c s t p q m k))⟩

def Row (a : Deg H) : Type := R.row a

instance : AddCommGroup (R.Row a) := inferInstanceAs (AddCommGroup (R.row a))

instance : Module Kᵐᵒᵖ (R.Row a) := inferInstanceAs (Module Kᵐᵒᵖ (R.row a))

variable {R} in
theorem Row.congr (f : R.Row a) (e : s = t) {p m k} : f.1 b s p m = f.1 b t p k := by subst e; rfl

def step (m : s ∈ Y.all.sec ↑(b - a)) : R.Row a →ₗ[Kᵐᵒᵖ] R.Row b :=
  ⟨⟨fun f => ⟨fun c t p k => f.1 c (t * s) p (Y.all.mul_mem_sub m k), fun c t u p k l => (f.congr (add_mul ..)).trans <| f.2.1 c _ _ p (Y.all.mul_mem_sub m k) (Y.all.mul_mem_sub m l),
    fun c e t u p q k l => (f.2.2 c e _ u p q (Y.all.mul_mem_sub m k) l).trans (f.congr (mul_assoc ..).symm)⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem step_step (m : s ∈ Y.all.sec ↑(b - a)) (k : t ∈ Y.all.sec ↑(c - b)) (f) : R.step k (R.step m f) = R.step (Y.all.mul_mem_sub m k) f :=
  Subtype.ext (funext₂ fun u _ => funext₂ fun _ _ => f.congr (b := u) (mul_assoc ..))

theorem step_add (m : s ∈ Y.all.sec ↑(b - a)) (k : t ∈ Y.all.sec ↑(b - a)) (f) : R.step (add_mem m k) f = R.step m f + R.step k f :=
  Subtype.ext (funext₂ fun e u => funext₂ fun p l => .trans (f.congr (mul_add u s t)) (f.2.1 e _ _ p (Y.all.mul_mem_sub m l) (Y.all.mul_mem_sub k l)))

abbrev module : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ) := .mk' (fun a => .of _ (R.Row a)) (fun _ _ _ m => ModuleCat.ofHom (R.step (value_mem m)))
  (fun _ _ _ _ p q => by ext f : 2; simpa only [map_add] using! R.step_add (value_mem p) (value_mem q) f)
  (fun a _ => by ext f : 2; exact Subtype.ext (funext₂ fun e u => funext₂ fun p l => Row.congr (R := R) f (by rw [_root_.map_one, mul_one])))
  fun _ _ _ _ _ p q _ => by ext f : 2; simpa only [_root_.map_mul] using! (R.step_step (value_mem p) (value_mem q) f).symm

theorem act_eq {x} (m : x ∈ Y.all.deg H (b - a)) : R.module.act a b x = ModuleCat.ofHom (R.step (value_mem m)) := GrMod.mk'_act m

theorem mul_eq (m : s ∈ Y.all.sec ↑(b - a)) : R.module.act a b (Y.all.of (b - a) s) = ModuleCat.ofHom (R.step m) := (R.act_eq (of_mem ..)).trans (by simp only [value_of m])

def val (p : IsConvex a.1) : R.Row a →ₗ[Kᵐᵒᵖ] Fin (n a) → K := ⟨⟨fun f => f.1 a 1 p (Y.all.one_mem_sub a), fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem val_eq (q : IsConvex b.1) (m : s ∈ Y.all.sec ↑(b - a)) (f) : R.val q (R.step m f) = f.1 b s q m := f.congr (one_mul s)

theorem val_step (p : IsConvex a.1) (q : IsConvex b.1) (m : s ∈ Y.all.sec ↑(b - a)) (f) : R.val q (R.step m f) = R.act a b s *ᵥ R.val p f :=
  (R.val_eq q m f).trans (.trans (f.congr (mul_one s).symm) (f.2.2 a b 1 s p q _ m).symm)

theorem ext {f g : R.Row a} (h : ∀ {b : Deg H} {s}, IsConvex b.1 → ∀ m : s ∈ Y.all.sec ↑(b - a), R.step m f = R.step m g) : f = g :=
  Subtype.ext (funext₂ fun _ _ => funext₂ fun q m => by rw [← val_eq, h q m, val_eq])

theorem val_injective (p : IsConvex a.1) : Function.Injective (R.val p) := fun _ _ e =>
  Subtype.ext (funext₂ fun _ _ => funext₂ fun q m => by rw [← val_eq, ← val_eq, R.val_step p, R.val_step p, e])

theorem range_val (p : IsConvex a.1) : (R.val p).range = Mx.img (R.act a a 1) := Submodule.ext fun _ =>
  ⟨fun ⟨f, e⟩ => ⟨_, (R.val_step p p (Y.all.one_mem_sub a) f).symm.trans ((R.val_eq ..).trans e)⟩, fun ⟨v, e⟩ =>
    ⟨⟨fun b s _ _ => R.act a b s *ᵥ v, fun _ _ _ q m k => by simp only [R.add p q m k, add_mulVec], fun _ _ _ _ q r m k => by simp only [mulVec_mulVec, R.mul p q r m k]⟩, e⟩⟩

theorem reach_eq (p : IsConvex a.1) (q : IsConvex b.1) (m : s ∈ Y.all.sec ↑(b - a)) : reach R.module a b s = Mx.rk (R.act a b s) := by
  rw [Model.reach, R.mul_eq m]
  refine congrArg ENNReal.toReal ((Rk.map_eq (R.val_injective q) (R.step m).range ⊥).symm.trans ?_)
  rw [← LinearMap.range_comp, show R.val q ∘ₗ R.step m = Mx.lin (R.act a b s) ∘ₗ R.val p from LinearMap.ext (R.val_step p q m), LinearMap.range_comp, range_val, ← Mx.img_mul,
    R.mul p p q (Y.all.one_mem_sub a) m, mul_one, Submodule.map_bot]

theorem act_zero (p : IsConvex a.1) (q : IsConvex b.1) : R.act a b 0 = 0 := by simpa using R.add p q (zero_mem _) (zero_mem _)

theorem step_comm {z : Subring.center Y.Ring} (m : s ∈ Y.all.sec ↑(b - a)) (k : z.1 ∈ Y.all.sec ↑(e - b)) (k' : z.1 ∈ Y.all.sec ↑(c - a)) (m' : s ∈ Y.all.sec ↑(e - c)) (f) :
    R.step k (R.step m f) = R.step m' (R.step k' f) := by simp only [step_step, Subring.mem_center_iff.1 z.2]

section
variable {R} {z : ι → Subring.center Y.Ring} (mem : ∀ i, (z i).1 ∈ Y.all.sec u)
  (inj : ∀ b : Deg H, IsConvex b.1 → Function.Injective fun f i => R.step (Model.Over.mem_step (mem i) b) f)
include inj

theorem injective (a) : Function.Injective fun f i => R.step (Model.Over.mem_step (mem i) a) f := fun f g e => R.ext fun q m => inj _ q <| funext fun i => by
  simp only [R.step_comm m _ (Model.Over.mem_step (mem i) a) (Model.Over.mem_shift m u)]; exact congrArg _ (congrFun e i)

theorem exists_div (k : IsConvex u.1) (f : ι → R.Row (a + u))
    (h : ∀ (b : Deg H) s, IsConvex b.1 → ∀ m : s ∈ Y.all.sec ↑(b - a), ∃ v, ∀ i, R.step (Model.Over.mem_step (mem i) b) v = R.step (Model.Over.mem_shift m u) (f i)) :
    ∃ g, ∀ i, R.step (Model.Over.mem_step (mem i) a) g = f i := by
  choose v e using h
  have mul (b c : Deg H) s t p q m (k : t ∈ Y.all.sec ↑(c - b)) : R.step k (v b s p m) = v c (t * s) q (Y.all.mul_mem_sub m k) := inj _ q <| funext fun i =>
    (R.step_comm k _ (Model.Over.mem_step (mem i) b) (Model.Over.mem_shift k u) _).trans (by dsimp only; rw [e, e, step_step])
  let g : R.Row a := ⟨fun b s p m => R.val p (v b s p m), fun b s t p m k => .trans (congrArg _ (inj _ p (funext fun i => by
    dsimp only; rw [map_add, e, e, e, ← step_add]))) (map_add (R.val p) ..), fun b c s t p q m k => (R.val_step p q k _).symm.trans (congrArg _ (mul ..))⟩
  have val {b : Deg H} {s} p (m : s ∈ Y.all.sec ↑(b - a)) : R.step m g = v b s p m :=
    Subtype.ext (funext₂ fun c t => funext₂ fun q k => (congrArg (R.val q) (mul b c s t p q m k)).symm.trans (R.val_eq ..))
  refine ⟨g, fun i => R.ext fun {b s} p m => inj _ p (funext fun j => ?_)⟩
  have o := Y.all.mul_mem_sub (Model.Over.mem_step (mem j) a) m
  simpa only [← val p o, step_step, mul_assoc, ← Subring.mem_center_iff.1 (z j).2 s, ← Subring.mem_center_iff.1 (z i).2 (s * z j),
    ← Subring.mem_center_iff.1 (z j).2 (s * z i), Subring.mem_center_iff.1 (z i).2 (z j)] using e b _ p o i

end

theorem bijective {z : Subring.center Y.Ring} (mem : z.1 ∈ Y.all.sec u) (k : IsConvex u.1) (h : ∀ b : Deg H, IsConvex b.1 → Function.Bijective (R.step (Model.Over.mem_step mem b))) (a) :
    Function.Bijective (R.step (Model.Over.mem_step mem a)) :=
  have inj b p : Function.Injective fun f (_ : Unit) => R.step (Model.Over.mem_step mem b) f := fun _ _ e => (h b p).1 (congrFun e ())
  ⟨fun _ _ e => injective (z := fun _ => z) (fun _ => mem) inj a (funext fun _ => e),
    fun f => (exists_div (z := fun _ => z) (fun _ => mem) inj k (fun _ => f) fun b _ p _ => ((h b p).2 _).imp fun _ e _ => e).imp fun _ e => e ()⟩

def IsRegular : Prop := Summit.Near.ExactOn (fun i a b => R.act a b (Y.all.value ((Y.all.axes H).x i))) fun a => Mx.img (R.act a a 1)

namespace IsRegular
variable {R} (h : R.IsRegular)
include h

theorem good (p : IsConvex a.1) : (Y.all.axes H).Good R.module a := by
  have val {g} (p : IsConvex g.1) v T : R.val (Summit.Near.ray_convex p _) (koszul (Y.all.axes H) R.module (g + #· • (Y.all.axes H).h) v T) =
      Summit.Near.koszulOf (fun i a b => R.act a b (Y.all.value ((Y.all.axes H).x i))) g (fun T => R.val (Summit.Near.ray_convex p _) (v T)) T := by
    refine (congrArg _ (koszul_apply ..)).trans ((map_sum ..).trans (.trans (sum_congr rfl fun i m => ?_) (Summit.Near.koszulOf_apply ..).symm))
    have : (Y.all.axes H).x i ∈ Y.all.deg H (g + #T • (Y.all.axes H).h - (g + #(T.erase i) • (Y.all.axes H).h)) := by
      rw [← card_erase_add_one m, succ_nsmul, ← add_assoc, add_sub_cancel_left]; exact (Y.all.axes H).mem i
    rw [R.act_eq this]; exact (map_zsmul ..).trans (congrArg _ (R.val_step _ _ (value_mem this) _))
  simpa using (good_iff_exact (M := R.module) (𝔸 := Y.all.axes H) (g := a)).2 (fun k v => ⟨fun z => by
    have p := Summit.Near.ray_convex p k
    obtain ⟨b, m, e⟩ := h _ p (fun T => R.val (Summit.Near.ray_convex p _) (v T)) (fun _ => (R.range_val _).le ⟨_, rfl⟩) (funext fun T => (val p v T).symm.trans (z ▸ map_zero _))
    choose w q using fun T => (R.range_val (Summit.Near.ray_convex p _)).ge (m T)
    exact ⟨w, funext fun T => R.val_injective _ ((val p w T).trans (congrFun ((congrArg _ (funext q)).trans e) T))⟩, by rintro ⟨v, rfl⟩; exact koszul_koszul v⟩) 0

theorem exists_kernel : ∃ (z : Fin (d + 1) → Subring.center Y.Ring) (m : ∀ i a, (z i).1 ∈ Y.all.sec ↑(a + 𝐡 - a)), ∀ a, Function.Injective (fun f i => R.step (m i a) f) ∧
    ∀ f : _ → R.Row (a + 𝐡), (∀ i j, R.step (m j _) (f i) = R.step (m i _) (f j)) → ∃ g, ∀ i, R.step (m i a) g = f i := by
  obtain ⟨z, chart, val⟩ := Summit.Near.exists_chart_eq Y H
  have mem i : (z i).1 ∈ Y.all.sec 𝐡 := Y.mem_of_isChart chart i
  have act i a f : R.module.act a (a + 𝐡) ((Y.all.axes H).x i) f = R.step (Model.Over.mem_step (mem i) a) f := by
    rw [R.act_eq (by rw [add_sub_cancel_left]; exact (Y.all.axes H).mem i)]; simp only [val]; rfl
  have off i a {c} (n : a + 𝐡 ≠ c) f : R.module.act a c ((Y.all.axes H).x i) f = 0 := by rw [R.module.act_of_ne ((Y.all.axes H).mem i) (by rwa [add_comm])]; rfl
  have ray {b : Deg H} (p : IsConvex b.1) (k : ℕ) := h.good (Summit.Near.ray_convex p k)
  have inj (b : Deg H) p : Function.Injective fun f i => R.step (Model.Over.mem_step (mem i) b) f := fun f g e =>
    injective_of_noZero (b := b + 𝐡) (ray (b := b) p) (y := (Y.all.axes H).x) (by rw [add_sub_cancel_left]; exact (Y.all.axes H).mem)
      (fun i => ⟨1, Ideal.subset_span ⟨i, (pow_one _).symm⟩⟩) (funext fun i => (act i b f).trans ((congrFun e i).trans (act i b g).symm))
  refine ⟨z, fun i => Model.Over.mem_step (mem i), fun a => ⟨injective mem inj a, fun f k => exists_div mem inj H.2 f fun b s p m =>
    (exists_glue (ray p) (fun i => R.step (Model.Over.mem_shift m 𝐡) (f i)) fun i j c => ?_).imp fun v e i => (act i b v).symm.trans (e i)⟩⟩
  obtain rfl | n := eq_or_ne (b + 𝐡 + 𝐡) c; swap; exact (off j _ n _).trans (off i _ n _).symm
  have turn i f := (act i _ _).trans (R.step_comm (Model.Over.mem_shift m 𝐡) _ (Model.Over.mem_step (mem i) _) (Model.Over.mem_shift (Model.Over.mem_shift m 𝐡) 𝐡) f)
  exact (turn j _).trans ((congrArg _ (k i j)).trans (turn i _).symm)

theorem finite : ∀ a, elen (R.module.obj a) ≠ ∞ := descend (fun _ p => (Rk.map_eq (R.val_injective p) ⊤ ⊥).symm.trans_ne (Rk.ne_top _ _)) fun a f => by
  obtain ⟨x, m, k⟩ := h.exists_kernel
  refine ne_top_of_le_ne_top (b := ∑ _ : Fin (d + 1), Rk (⊤ : Submodule Kᵐᵒᵖ (R.Row (a + 𝐡))) ⊥) (ENNReal.sum_ne_top.2 fun _ _ => f) ?_
  rw [← Rk.pi, Submodule.pi_top, Submodule.pi_univ_bot]
  exact (Rk.map_eq (f := .pi fun i => R.step (m i a)) (k a).1 ⊤ ⊥).ge.trans (Rk.mono le_top bot_le)

end IsRegular

end Cone

end FormsAsCovers.Summit.Weak

import GaussianModel.SteinbergRankThree.GaussPoints.Place.BaseChange.FunctionField
import GaussianModel.SteinbergRankThree.Separation.Contacts.RegularValues
import GaussianModel.SteinbergRankThree.Separation.Tubes.Defs

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Place W σ}
  {ι μ : Type} [Finite ι] [Finite μ] {y y' : CMPoint} {j : ℤ}

namespace Place

theorem mem_pairs {φ : Z × Addrˣ} : φ ∈ x.pairs ↔ φ ∈ W.pairs ∧ ∃ j : ℤ, φ.1 = x.θ ^ j :=
  and_congr_right' (exists_congr fun _ => eq_comm)

variable (x) in
@[simps] def frobPair : x.pairs := ⟨(x.θ, x.s.gl (firstGL x.ϖ)), x.mem, Subgroup.mem_zpowers _⟩

theorem moves (o : y.Ordinary x.𝒟.emb x.s) (j : ℤ) : W.Moves (x.frobPair ^ j).1 y y := by
  have := x.𝒟.moves o (⟨x.θ, x.θ_mem⟩ ^ j)
  rw [map_zpow] at this; convert this using 2
  simp [Weil.Local.pair, x.val_θ]

end Place

namespace Setting
variable (𝓢 : Setting 𝓜 x)

theorem ρ_eq (g : Gt) (X : 𝓢.F.Sub ι) : 𝓢.ρ.toAction g X = 𝓢.v.act g X :=
  𝓢.emb_ext _ ((𝓢.v.act g).after (.id _) fun _ _ _ => 𝓢.field_eq.ge trivial)
    (fun X => (𝓢.ρ.const g (𝓢.const_self X)).trans (𝓢.v.act_const g (𝓢.const_self X)).symm)
    (fun X => (𝓢.act_original _ X).trans ((congrArg _ (𝓜.act_translate (g := g) rfl X)).trans (𝓢.toOver.act_original g X).symm)) X

theorem exists_sym (φ : x.pairs) : ∃ f : 𝓢.v.toGround.Hom 𝓢.v.toGround (scaling φ.1), f.emb = (𝓢.act φ).toPartialFieldEmb _ ∧
    ∀ T ∈ 𝓢.v.frames, ∀ ψ, 𝓢.act φ (T.K 𝓢.v.pt ψ) = (f.frame T).K 𝓢.v.pt ((scaling φ.1).app ψ) := by
  obtain ⟨j, e⟩ := (Place.mem_pairs.1 φ.2).2
  obtain ⟨f, a, b⟩ := 𝓢.ext.exists_hom_of_frames (Frame.map_injective _) 𝓢.frames_eq_image (𝓢.toHom.comp (𝓜.sym ⟨φ.1, φ.2.1⟩) le_rfl (one_mul _).symm)
    ((𝓢.act φ).toPartialFieldEmb _) (fun c => by obtain ⟨X, rfl⟩ := 𝓢.exists_const c; exact (congrArg _ (𝓢.act_const e X)).mpr (𝓢.const_self _))
    fun X c => (𝓢.act_original φ X).trans (congrArg (fun X => 𝓢.old X) (𝓜.sym_emb _ c).symm)
  refine ⟨f, a, fun _ n ψ => ?_⟩
  obtain ⟨T, m, rfl⟩ := 𝓢.frames_eq_image.le n
  rw [← Over.baseChange_K, 𝓢.act_original, 𝓜.act_K _ (𝓜.v.subset m), Over.baseChange_K]; exact congr($((b T).symm).K _ _)

def actMap (φ : x.pairs) : 𝓢.v.Map 𝓢.v (scaling φ.1) where
  emb := (𝓢.act φ).toPartialFieldEmb _
  bound_le := le_rfl
  const c := by obtain ⟨f, e, -⟩ := 𝓢.exists_sym φ; have h := f.const c; rwa [e] at h
  frame m := have ⟨f, _, k⟩ := 𝓢.exists_sym φ; ⟨_, f.mem m, f.width_eq m, k _ m⟩

def Takes (y : CMPoint) (A : 𝓢.F.Sub ι) (Y : x.L.Sub ι) : Prop :=
  ∀ (Ω : Lin) [Tensor Ω] [Complete Ω] (e : SitedFieldEmbedding x.L Ω) (ξ : Galois.Point 𝓢.F Ω), ξ.Over 𝓢.const e →
    (∀ T ψ (g : 𝔾), 𝓜.S.Fits T ψ → ξ (𝓢.old (T.K (g • 𝓜.v.pt) ψ)) = ξ (𝓢.old (T.K (g • 𝓜.cm y) ψ))) → ξ A = e Y

variable (x) in
def _root_.SteinbergRankThree.Gauss.Place.Fixes (y : CMPoint) : Prop := ∀ φ : x.pairs, ∃ y', W.Moves φ.1 y y'

theorem _root_.SteinbergRankThree.Gauss.Place.Fixes.moves {φ : x.pairs} (f : x.Fixes y) (m : W.Moves φ.1 y y') : x.Fixes y' := fun ψ =>
  (f (φ * ψ)).imp fun _ h => by simpa using m.inv.mul h

theorem _root_.SteinbergRankThree.Gauss.Place.Fixes.smul (f : x.Fixes y) (g : Gt) : x.Fixes (g • y) := f.moves (φ := (x.shift g)⁻¹) (W.moves_one g y).inv

def Regular (A : 𝓢.F.Sub ι) : Prop := ∀ y, x.Fixes y → ∃ Y, 𝓢.Takes y A Y

variable {𝓢} {A : 𝓢.F.Sub ι} {Y : x.L.Sub ι} {φ : x.pairs}

theorem Takes.val (h : 𝓢.Takes y A Y) : 𝓢.val y A = 𝓢.incl Y := h _ _ _ ⟨fun X => 𝓢.val_const y X⟩ fun _ _ g f => 𝓢.val_K y g f

theorem takes_K {T ψ} (w : 𝓜.S.Wide T ψ) {Y} (h : 𝓜.const Y = T.K (𝓜.cm y) ψ) (r : rk Y ≤ rk (T.K 𝓜.v.pt ψ)) :
    𝓢.Takes y (𝓢.old (T.K 𝓜.v.pt ψ)) (x.old Y) := fun Ω _ _ e ξ o k => by
  have c (X : K.Sub Unit) : ξ (𝓢.old (𝓜.const X)) = e (x.old X) := by rw [𝓢.const_compatibility, o.eq]
  refine ξ.eq_of_le ?_ (by simpa using r)
  rw [← c, h]
  refine Generation.profile_induction (p := fun ψ => ξ (𝓢.old (T.K 𝓜.v.pt ψ)) ≤ ξ (𝓢.old (T.K (𝓜.cm y) ψ))) 𝓜.v.tower.small
    (fun ψ χ a b => ?_) (fun g χ _ s l => ?_) Level.bot_fixes
  · have n (ψ) := 𝓜.const.range_apply.1 (𝓜.const_eq.le (𝓜.rational y T (𝓜.frames_eq.ge w.mem) ψ))
    choose C n using n
    rw [T.K_sup, T.K_sup, 𝓢.old.map_inf]
    refine (le_inf ((ξ.mono inf_le_left).trans a) ((ξ.mono inf_le_right).trans b)).trans_eq ?_
    rw [← n, ← n, ← 𝓜.const.map_inf, c, c, c, x.old.map_inf, e.map_inf]
  · have f : 𝓜.S.Fits (T.translate g) χ := ⟨𝓜.S.translate_mem w.mem g, s,
      (mul_le_mul_of_nonneg_left (χ.peak_translate g ▸ Divisor.peak_mono l) 𝓜.S.bound_pos.le).trans w.wide⟩
    simpa using (k _ _ 1 f).le

theorem Takes.moves (h : 𝓢.Takes y A Y) (m : W.Moves φ.1 y y') (e : φ.1.1 = x.θ ^ j) : 𝓢.Takes y' (𝓢.act φ A) (x.frob j Y) := fun Ω _ _ i ξ o k => by
  refine h Ω (i.comp (x.frob j)) (ξ.comp (𝓢.act φ).toPoint) ⟨fun X => by simp [𝓢.act_const e, o.eq]⟩ fun T ψ g f => ?_
  let π : W.pairs := ⟨φ.1, φ.2.1⟩
  have t := 𝓜.frames_eq.ge f.mem
  obtain ⟨χ, w, n⟩ : ∃ χ : Profile 𝔾, χ.peak = ψ.peak ∧ ∀ z, T.K (g • z) ψ = T.K z χ := ⟨_, ψ.peak_about g, fun z => T.K_smul g z ψ⟩
  have r : rk (T.K (𝓜.cm y) χ) = rk (T.K 𝓜.v.pt χ) := by rw [← n, ← n, 𝓜.S.rk_K f, 𝓜.S.rk_K f]
  have a := 𝓜.act_K π f.mem χ
  have b := 𝓜.act_cm π f.mem m χ
  obtain ⟨C, c⟩ := 𝓜.const.range_apply.1 (𝓜.const_eq.le (𝓜.rational y' _ ((𝓜.sym π).mem t) ((scaling π.1).app χ)))
  simp only [Galois.Point.comp_apply, SitedFieldEmbedding.toPoint_apply, 𝓢.act_original, n]
  rw [a, b, ← c, 𝓢.const_compatibility, o.eq]
  refine takes_K ((𝓜.sym π).wide le_rfl t ⟨f.mem, w ▸ f.wide⟩) c ?_ Ω i ξ o k
  rw [← 𝓜.const.rk_eq, c, ← a, ← b, (𝓜.act π).rk_eq, (𝓜.act π).rk_eq, r]

theorem Regular.act (h : 𝓢.Regular A) (φ) : 𝓢.Regular (𝓢.act φ A) := fun _ f =>
  have ⟨_, m⟩ := f φ⁻¹
  have ⟨_, t⟩ := h _ (f.moves m)
  have ⟨_, e⟩ := (Place.mem_pairs.1 φ.2).2
  ⟨_, t.moves (by simpa using m.inv) e⟩

theorem takes_const (Y : x.L.Sub ι) : 𝓢.Takes y (𝓢.const Y) Y := fun _ _ _ _ _ o _ => o.1 Y

theorem regular_const (Y : x.L.Sub ι) : 𝓢.Regular (𝓢.const Y) := fun _ _ => ⟨Y, fun _ _ _ _ _ o _ => o.1 Y⟩

theorem exists_takes_baseChange {X} (r : X ∈ 𝓜.v.regular) (y) : ∃ Y, 𝓢.Takes y (𝓢.old X) (x.old Y) := by
  obtain c | ⟨T, m, g, ψ, f, rfl⟩ := r
  · obtain ⟨Y, rfl⟩ := 𝓜.const.range_apply.1 (𝓜.const_eq.le c)
    exact ⟨Y, 𝓢.const_compatibility Y ▸ takes_const _⟩
  obtain ⟨Y, c⟩ := 𝓜.const.range_apply.1 (𝓜.const_eq.le ((𝓜.rational y).smul g T m ψ))
  exact ⟨Y, fun _ _ _ _ _ o k => by rw [k T ψ g f, ← c, 𝓢.const_compatibility, o.eq]⟩

theorem regular_baseChange {X} (r : X ∈ 𝓜.v.regular) : 𝓢.Regular (𝓢.old X) := fun y _ => (exists_takes_baseChange r y).elim fun _ h => ⟨_, h⟩

end Setting

end SteinbergRankThree.Gauss

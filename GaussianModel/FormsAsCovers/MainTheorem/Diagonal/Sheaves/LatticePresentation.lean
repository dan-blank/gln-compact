import GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.AmbientLimit
import GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.BaseChange
import GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Main
import GaussianModel.FormsAsCovers.MainTheorem.Model.ThickAlongDivisor
import GaussianModel.FormsAsCovers.MainTheorem.Model.Quotient

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open CategoryTheory RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large PartialClassEmbedding
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

theorem exists_rounds_ker {G B S R V : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r b : ℕ} {𝔸 : Axes 𝒜 r} [Ring R]
    [BigLength R] [AddCommGroup V] [Module R V] {ρ : B →+* Module.End R V} {Γ M} {η : ℝ≥0} (φ : Γ ⟶ M) (v : Γ ⟶ amb 𝒜 ρ) (i : IsAmbient 𝔸 ρ) (inj : ∀ a, Function.Injective (v.app a))
    (good : ∀ n ≤ b, 𝔸.Good Γ (n • 𝔸.h) ∧ 𝔸.Good M (n • 𝔸.h)) (onto : ∀ n ≤ b, 𝔤 ⊤ (φ.app (n • 𝔸.h)).hom.range ≤ η) (x y) :
    ∃ (E : 𝔸.Mod R) (f : _), Rounds (ρ := ρ) b (fun a => (φ.app a).hom.ker.map (v.app a).hom) η E f ∧ IsExt E ⟨(𝔸.of R).obj Γ, x⟩ ⟨(𝔸.of R).obj M, y⟩ := by
  obtain ⟨K, k, δ, t⟩ := IsTri.cocone ((𝔸.of R).map φ)
  have left := cohomologyLength_eq_hrank_add ⟨_, Pretriangulated.inv_rot_of_distTriang _ t⟩
  have mid := cohomologyLength_eq_hrank_add ⟨δ, t⟩
  have right := cohomologyLength_eq_hrank_add (f := (𝔸.of R).map φ) (g := δ) ⟨_, Pretriangulated.rot_of_distTriang _ t⟩
  have next := cohomologyLength_eq_hrank_add (f := δ) ⟨_, Pretriangulated.rot_of_distTriang _ (Pretriangulated.rot_of_distTriang _ t)⟩
  replace left (a j) : K.hl a j ≤ ((𝔸.of R).obj M).hl a (j + -1) + hrank k a j := (left a j).trans_le (add_le_add ((hrank_le_src ..).trans (cohomologyLength_shift₂ ..).le) le_rfl)
  replace next (a j) : K.hl a (j + 1) ≤ hrank δ a j + ((𝔸.of R).obj Γ).hl a (j + 1) :=
    (cohomologyLength_shift₂ ..).ge.trans ((next a j).trans_le (add_le_add le_rfl ((hrank_le_tgt ..).trans (cohomologyLength_shift₂ ..).le)))
  have zero (n) (l : n ≤ b) (j : ℤ) (a : j ≠ 0) (c : j ≠ 1) : K.hl (n • 𝔸.h) j = 0 := by
    grw [← le_zero_iff, left, hrank_le_tgt, cohomologyLength_of_good₂ (good n l).1, cohomologyLength_of_good₂ (good n l).2]; simp [a, show j + -1 ≠ 0 by lia]
  have natural {Γ M} (φ : Γ ⟶ M) (a) : ((Sec 𝔸 R a).map ((𝔸.of R).map φ)).hom ∘ₗ ((toSec 𝔸 R a).app Γ).hom = ((toSec 𝔸 R a).app M).hom ∘ₗ (φ.app a).hom :=
    congr($((toSec 𝔸 R a).naturality φ).hom).symm
  have rows (a) (g : 𝔸.Good Γ a ∧ 𝔸.Good M a) : letI Z := (φ.app a).hom.ker.map ((toSec 𝔸 R a).app Γ).hom
      𝔤 (rng k a) Z ≤ 0 ∧ 𝔤 Z (rng k a) ≤ 0 := by
    have sub : rng k a ≤ ((Sec 𝔸 R a).map ((𝔸.of R).map φ)).hom.ker := LinearMap.range_le_ker_iff.2 (by
      rw [← ModuleCat.hom_comp, ← Functor.map_comp, show k ≫ (𝔸.of R).map φ = 0 from Pretriangulated.comp_distTriang_mor_zero₁₂ _ t, Functor.map_zero]; rfl)
    have e := (𝔤).map_add_ker ((Sec 𝔸 R a).map ((𝔸.of R).map φ)).hom (rng (𝟙 _) a)
    rw [← rng_comp, Category.id_comp, gauge_rng, gauge_rng, show rng (𝟙 ((𝔸.of R).obj Γ)) a = ⊤ by simp [rng], top_inf_eq, ← (𝔤).add_of_le sub bot_le, gauge_rng, add_left_comm,
      add_comm (hrank ..), ← mid] at e
    constructor
    · grw [sub, (𝔤).triangle (LinearMap.ker _) (((toSec 𝔸 R a).app Γ).hom.range ⊓ ((Sec 𝔸 R a).map ((𝔸.of R).map φ)).hom.ker), (𝔤).inf_self,
        ((𝔤).mono_left le_top).trans (null_toSec g.1).2.le, ← Submodule.map_comap_eq, (𝔤).map_le, ← LinearMap.ker_comp, natural, LinearMap.ker_comp, zero_add]
      exact ((𝔤).comap_le ..).trans (null_toSec g.2).1.le
    · refine ((𝔤).mono_left ?_).trans (ENNReal.le_of_add_le_add_right (cohomologyLength_ne_top₂ x a 0) (e.trans (zero_add _).symm).le)
      rw [Submodule.map_le_iff_le_comap, ← LinearMap.ker_comp, natural]; exact LinearMap.ker_le_ker_comp ..
  have near (n l) := (rows _ (good n l)).imp ((𝔤).map_le ((Sec 𝔸 R _).map ((𝔸.of R).map v)).hom ..).trans ((𝔤).map_le ((Sec 𝔸 R _).map ((𝔸.of R).map v)).hom ..).trans
  simp only [← rng_comp, ← Submodule.map_comp, natural] at near; simp only [Submodule.map_comp] at near
  refine ⟨⟨K, (isFin _).ext_of_isTriangulatedClosed₁ _ t x y⟩, k ≫ (𝔸.of R).map v, ⟨i, fun a j l => ?_, fun n l j z => zero n l j z.ne (by lia), fun n l j z => ?_, fun n l => ?_,
    fun n l => (near n l).1.trans bot_le, fun n l => (near n l).2.trans bot_le⟩, FinPart.isExt_iff.2 ⟨_, _, _, t⟩⟩ <;> dsimp only
  · grw [← le_zero_iff, left, hrank_le_tgt, cohomologyLength_of_obj_eq_zero _ _ (by lia), cohomologyLength_of_obj_eq_zero _ _ (by lia), add_zero]
  · obtain rfl | ne := eq_or_ne j (0 + 1)
    swap; · exact (zero n l j z.ne' ne).trans_le bot_le
    grw [next, cohomologyLength_of_good₂ (good n l).1, ite_eq_right z.ne', add_zero]
    refine ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top (cohomologyLength_ne_top₂ x (n • 𝔸.h) 0) (hrank_le_src ((𝔸.of R).map φ) ..)) ?_
    grw [← right, cohomologyLength_of_good₂ (good n l).2, ite_eq_left rfl, ← imageLength_of_epi (𝟙 _), erank_eq, le_top (a := LinearMap.range _), (𝔤).triangle ⊤, onto n l, add_comm, ← gauge_rng,
      ← gauge_map (null_toSec (good n l).2).1, Submodule.map_bot, ← LinearMap.range_comp, ← natural, LinearMap.range_comp_le_range]; rfl
  · grw [left, cohomologyLength_of_obj_eq_zero _ _ (by simp), zero_add, ← gauge_rng, ← gauge_rng, (𝔤).triangle (rng k _), (rows _ (good n l)).1, zero_add, (𝔤).map_bot, (𝔤).anti_right bot_le,
      ← (𝔤).map_eq (inj (n • 𝔸.h)), Submodule.map_bot]
    exact (i.gauge_bot (a := n • 𝔸.h) _).ge.trans (((𝔤).triangle ..).trans (add_le_of_nonpos_left (near n l).2))

open GaussianFoundations.Laurent Grand.Limit Model Model.Over Tests.Filtration

theorem gauge_eq_Rk {K V : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] (M N : Submodule Kᵐᵒᵖ V) : 𝔤 M N = QuaternionForms.Rk M N := (gauge_eq M N).trans <| by
  change QuaternionForms.Rk (⊤ : Submodule Kᵐᵒᵖ (M.map N.mkQ)) ⊥ = _
  rw [← QuaternionForms.Rk.map_eq (Submodule.injective_subtype _), Submodule.map_subtype_top, Submodule.map_bot, QuaternionForms.Rk.map_bot, N.ker_mkQ]

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} (E : Y.Sheaf H) (A : Native X) (Γ Z : Deg H → A.Sub) (r θ : ℝ) (η : ℝ≥0)

local notation "𝐡" => Tests.Space.polar H

structure Presents : Prop where
  top : A.Lattice Γ
  bot : A.Lattice Z
  le : Z ≤ Γ
  size {a : Deg H} : IsConvex a.1 → 𝔤 (Γ a) ⊥ = .ofReal (r * X.vol a)
  kills {D} {a c : Deg H} : 0 ≤ D → Kills E.M D → a.1 + D ≤ c.1 → Γ a ≤ Z c
  quot {a : Deg H} : IsConvex a.1 → 𝔤 (Γ a) (Z a) ≤ .ofReal (E.size (a + 𝐡))
  onto {t : ℝ} {n : ℕ} : θ ≤ t → t ≤ θ + n → .ofReal (E.size (t • 𝐡 + 𝐡)) ≤ 𝔤 (Γ (t • 𝐡)) (Z (t • 𝐡)) + ↑((d + 1) ^ (d * n) * η)
  has {T : Test (X.self.all.axes H)} {t : ℝ} {b n : ℕ} : T.IsPlain → 0 ≤ T.γ.1 → θ ≤ t → b + t ≤ θ + n → ∃ a, T.Has (A.action H).hom b (fun g => Γ (g + t • 𝐡)) 0 a ∧
    T.Has (A.action H).hom b (fun g => Z (g + t • 𝐡)) ((d + 1) ^ (d * n) * η) (a - ∑ g ∈ T.t.support, T.t g * E.hilbert (g + t • 𝐡 + 𝐡))

variable {E r θ η}

theorem has_ker {T : Test (X.self.all.axes H)} (plain : T.IsPlain) (pos : 0 ≤ T.γ.1) (big : X.IsBig H) {V : Type} [AddCommGroup V] [Module Y.Cᵐᵒᵖ V] (y : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V)
    {F : Y.Sheaf H} (φ : F.M ⟶ E.M) (v : F.M ⟶ amb _ (y.comp (Y.fn.comp Y.all.value))) (inj : ∀ a, Function.Injective (v.app a)) {b : ℕ}
    (onto : ∀ n ≤ b, 𝔤 ⊤ (φ.app (n • 𝐡)).hom.range ≤ η) : T.Has (Native.action H ⟨Y.Cᵐᵒᵖ, V, y.comp (groundFn Y).toRingHom⟩).hom b (fun a => (φ.app a).hom.ker.map (v.app a).hom) η
      (PartialClassEmbedding.value T.t F.cx - PartialClassEmbedding.value T.t E.cx) := by
  have eqn {g : Deg H} (p : 0 ≤ g.1) : ((Y.all.cox H).form g).x = Y.all.of g 1 := ite_eq_left p
  obtain ⟨K, f, rounds, ext⟩ := exists_rounds_ker (𝔸 := Y.all.axes H) (b := b) φ v (.of_form ((Y.all.cox H).form 𝐡)
    ((Y.all.rich H).irrelevant 1 one_pos _ (by rw [one_smul]; exact ((Y.all.cox H).form 𝐡).mem)) (by
    rw [eqn (g := 𝐡) big.nonneg, RingHom.comp_apply, RingHom.comp_apply, value_of (Y.all.one big.nonneg), map_one, map_one]; exact Function.bijective_id)) inj (fun n _ => ⟨F.regular _ (nsmul_mem H.2 n), E.regular _ (nsmul_mem H.2 n)⟩) onto F.cx.2 E.cx.2
  obtain ⟨Q, g, rounds, value, res⟩ := (proper_of (isProper_ground Y H) rfl).rounds (Y.all.rich H) rounds
  rw [← IsAction.ext (Native.action H ⟨Y.Cᵐᵒᵖ, V, y.comp (groundFn Y).toRingHom⟩) (f := (y.comp (Y.fn.comp Y.all.value)).comp (groundMap Y H).alg) fun g s m => by
    simp only [RingHom.comp_apply, (groundMap Y H).alg_of m, value_of ((groundMap Y H).mem m)]; exact congrArg y (fn_ground Y s)]
  refine ⟨Q, g, rounds, (Infinity.Thickness.isTriClass_thick.ext₁ ext (F.isThickCx.along pos) (E.isThickCx.along pos)).congr' (eventually_mem_nhdsWithin.mono fun δ p =>
    (res _ _ (T.powers.deg δ) ?_).symm), ?_⟩
  · rw [← of_value (T.ξ δ).mem, (groundMap Y H).alg_of (value_mem (T.ξ δ).mem), plain.2 δ p, map_one, T.powers.deg]; exact (eqn (g := δ • T.γ) (smul_nonneg (le_of_lt p) pos)).symm
  rw [value]; simp only [PartialClassEmbedding.value, show ∀ a, F.cx.obj.chi a = K.obj.chi a + E.cx.obj.chi a from fun a => chi_additive (𝔸 := Y.all.axes H) (R := Y.Cᵐᵒᵖ) a ext, mul_add, Finset.sum_add_distrib]; simp

variable (Y) in
abbrev Native.free (pos : 0 < r) : Native X :=
  ⟨Y.flat.Cᵐᵒᵖ, Free.FreeAmbientModule Y pos, (Module.toModuleEnd (S := Y.flat.Fn) Y.flat.Cᵐᵒᵖ (Free.FreeAmbientModule Y pos)).comp (groundFn Y.flat).toRingHom⟩

end FormsAsCovers.Summit.Diagonal

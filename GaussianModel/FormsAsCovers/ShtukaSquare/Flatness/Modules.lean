import GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.Main

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Submodule
open scoped ENNReal

theorem len_range {K Λ V : Type} [OpField K] [Ring Λ] [AddCommGroup V] [Module Λ V] (G : Gauge Λ) (fin : G (⊤ : Submodule Λ V) ⊥ ≠ ∞)
    (ρ : K →+* Module.End Λ V) (c : K) : (G (ρ c).range ⊥).toReal = ‖c‖ * (G (⊤ : Submodule Λ V) ⊥).toReal := by
  have f (X : Submodule Λ V) : G X ⊥ ≠ ∞ := ne_top_of_le_ne_top fin (G.mono_left le_top)
  have le {X Y : Submodule Λ V} (h : X ≤ Y) := ENNReal.toReal_mono (f Y) (G.mono_left h)
  obtain z | p := (ENNReal.toReal_nonneg (a := G (⊤ : Submodule Λ V) ⊥)).eq_or_lt
  · rw [← z, mul_zero]; exact ((le le_top).trans z.ge).antisymm ENNReal.toReal_nonneg
  let _ : Norm (Module.End Λ V) := ⟨fun x => (G x.range ⊥).toReal / (G (⊤ : Submodule Λ V) ⊥).toReal⟩
  have : Hall.IsRank (Module.End Λ V) := {
    one := (div_eq_one_iff_eq p.ne').2 (by rw [Module.End.one_eq_id, LinearMap.range_id])
    add_le x y := (div_le_div_of_nonneg_right (ENNReal.toReal_le_add ((G.mono_left (x.range_add_le y)).trans (G.sup_le_add ..)) (f _) (f _)) p.le).trans
      (add_div ..).le
    left x y := div_le_div_of_nonneg_right (le (LinearMap.range_comp_le_range ..)) p.le
    right x y := div_le_div_of_nonneg_right (ENNReal.toReal_mono (f _) (by simpa [Module.End.mul_eq_comp, LinearMap.range_comp] using G.map_le x y.range ⊥)) p.le
    split {e x y} a b c d := by
      have i : x.range ⊓ y.range = ⊥ := bot_unique fun v ⟨⟨p, h⟩, q, k⟩ => by
        rw [← h, ← a, Module.End.mul_apply, h, ← k, ← Module.End.mul_apply, c]; rfl
      have r (z) : ((x + y) * z).range ≤ (x + y).range := LinearMap.range_comp_le_range ..
      have s : (x + y).range = x.range ⊔ y.range :=
        (x.range_add_le y).antisymm (sup_le (by simpa [add_mul, b, d] using r e) (by simpa [mul_sub, add_mul, b, d] using r (1 - e)))
      refine .trans (congrArg (· / _) ?_) (add_div ..)
      rw [← ENNReal.toReal_add (f _) (f _), ← G.sup_add_inf bot_le, i, s, G.self, add_zero] }
  exact (div_eq_iff p.ne').1 (Hall.norm_act ρ c)

variable {R : Type} [Sections R] {s s' c : R} {a b t w : ℝ} {F F' : Set R}

variable (R) in
structure Mod where
  Λ : Type
  [ring : Ring Λ]
  G : Gauge Λ
  V : Type
  [group : AddCommGroup V]
  [module : Module Λ V]
  deg : ℝ → Submodule Λ V
  act : ℝ → R → Module.End Λ V
  act_mem {a t : ℝ} {s : R} {ξ : V} : s ∈ sec R a → ξ ∈ deg t → act a s ξ ∈ deg (a + t)
  act_one : act 0 1 = 1
  act_add {a : ℝ} {s s' : R} : s ∈ sec R a → s' ∈ sec R a → act a (s + s') = act a s + act a s'
  act_mul {a b : ℝ} {s s' : R} : s ∈ sec R a → s' ∈ sec R b → act (a + b) (s * s') = act a s * act b s'
  finite (t : ℝ) : G (deg t) ⊥ ≠ ∞

attribute [instance] Mod.ring Mod.group Mod.module

abbrev Space.toMod (Y : Space R) : Mod R where
  Λ := Y.Λ
  G := Y.G
  V := Y.Amb
  deg := Y.Γ
  act _ := Y.act
  act_mem := Y.smul_mem
  act_one := LinearMap.ext (one_smul R)
  act_add _ _ := LinearMap.ext fun _ => add_smul ..
  act_mul _ _ := LinearMap.ext fun _ => mul_smul ..
  finite := Y.finite

namespace Mod
variable (M : Mod R) {X Z : Submodule M.Λ M.V}

def len (X Z : Submodule M.Λ M.V) : ℝ := (M.G X Z).toReal

def im (w : ℝ) (s : R) (t : ℝ) : Submodule M.Λ M.V := (M.deg (t - w)).map (M.act w s)

def row (w : ℝ) (F : Set R) (t : ℝ) : Submodule M.Λ M.V := ⨆ f ∈ F, M.im w f t

theorem len_const (h : c ∈ consts R) (t) : M.len (M.im 0 c t) ⊥ = ‖c‖ * M.len (M.deg t) ⊥ := by
  let ρ : QuaternionForms.Const R →+* Module.End M.Λ (M.deg t) := .mk' {
    toFun c := (M.act 0 c).restrict fun _ m => by simpa using M.act_mem (const_mem c.mem) m
    map_one' := by ext; simp [M.act_one]
    map_mul' c d := by ext x; simpa using congr($(M.act_mul (const_mem c.mem) (const_mem d.mem)) x) }
    fun c d => by ext; simp [M.act_add (const_mem c.mem) (const_mem d.mem)]
  have := len_range M.G (by simpa using M.finite t) ρ (.mk c h)
  rw [M.G.top_bot_subtype, ← M.G.map_eq (M.deg t).injective_subtype, Submodule.map_bot, ← LinearMap.range_comp] at this
  rw [len, im, sub_zero]; nth_rw 1 [← (M.deg t).range_subtype]; rw [← LinearMap.range_comp]; exact this

def Generated (T t : ℝ) : Prop := M.G (M.deg t) (M.row T (sec R T) t) = 0

end Mod

variable {𝔾 : Type} [Group 𝔾] [MulSemiringAction 𝔾 R] {Y : Geometry R} {𝓜 𝔤 : AddSubgroup R} {T C r : ℝ}

end FormsAsCovers.Blur

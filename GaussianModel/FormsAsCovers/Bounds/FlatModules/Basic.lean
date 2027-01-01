import GaussianModel.FormsAsCovers.Bounds.FlatModules.Defs

noncomputable section
namespace FormsAsCovers.Bound.Flat
open RamanujanBound Submodule

variable {Λ ι : Type} [Ring Λ] {V V' : Values} {Z : Set Λ} {a : Λ}

namespace Mod
variable (W : Mod Λ V) {A B Q : Mod Λ V}

section
variable {K K' : Submodule V.R W.M}

theorem dim_ne (K : Submodule V.R W.M) : moduleLength V.R K ≠ ⊤ := ne_top_of_le_ne_top W.finite (moduleLength_submodule_le K)
theorem dim_nonneg (K) : 0 ≤ W.dim K := ENNReal.toReal_nonneg
theorem len_nonneg : 0 ≤ W.len := ENNReal.toReal_nonneg
theorem dim_mono (h : K ≤ K') : W.dim K ≤ W.dim K' := ENNReal.toReal_mono (W.dim_ne _) (moduleLength_mono h)
@[simp] theorem dim_top : W.dim ⊤ = W.len := by simp [dim, len]
@[simp] theorem dim_bot : W.dim ⊥ = 0 := by simp [dim]
theorem dim_le (K) : W.dim K ≤ W.len := W.dim_top ▸ W.dim_mono le_top

theorem module_length_comap_subtype (K K' : Submodule V.R W.M) : moduleLength V.R (K'.comap K.subtype) = moduleLength V.R ↥(K ⊓ K') := by
  rw [← map_comap_subtype]; exact moduleLength_congr (equivSubtypeMap _ _)

theorem module_length_map {N : Type} [AddCommGroup N] [Module V.R N] (f : W.M →ₗ[V.R] N) (K) :
    (moduleLength V.R (K.map f)).toReal = W.dim K - W.dim (K ⊓ f.ker) := by
  have := moduleLength_eq_ker_add_range (f ∘ₗ K.subtype)
  rw [LinearMap.ker_comp, module_length_comap_subtype, LinearMap.range_comp, range_subtype] at this
  rw [dim, this, ENNReal.toReal_add (W.dim_ne _) (ne_top_of_le_ne_top (W.dim_ne K) (moduleLength_map_le ..)), dim]; ring

theorem dim_map (f : A.M →ₗ[V.R] B.M) (K) : B.dim (K.map f) = A.dim K - A.dim (K ⊓ f.ker) := A.module_length_map f K

theorem dim_sup (K K') : W.dim (K ⊔ K') = W.dim K + W.dim K' - W.dim (K ⊓ K') := by
  have a := W.module_length_map K'.mkQ K
  have b := W.module_length_map K'.mkQ (K ⊔ K')
  rw [Submodule.map_sup, mkQ_map_self, sup_bot_eq, ker_mkQ, inf_of_le_right le_sup_right] at b
  rw [ker_mkQ] at a; linarith

end

abbrev im (a : Λ) : Submodule V.R W.M := LinearMap.range (W.act a)

theorem im_mul (a b) : W.im (a * b) = (W.im b).map (W.act a) := by rw [im, map_mul]; exact LinearMap.range_comp ..

theorem im_le {a b : Λ} (h : a ∣ b) : W.im b ≤ W.im a := by obtain ⟨c, rfl⟩ := h; rw [im_mul]; exact LinearMap.map_le_range

theorem corank_of_zero (h : W.act a = 0) : W.corank a = W.len := by simp [corank, h]
@[simp] theorem corank_zero : W.corank 0 = W.len := W.corank_of_zero (map_zero _)
@[simp] theorem im_one : W.im 1 = ⊤ := by simp [im, Module.End.one_eq_id]
@[simp] theorem corank_one : W.corank 1 = 0 := by rw [corank, ← im, im_one, dim_top, sub_self]

theorem corank_eq_ker (a) : W.corank a = W.dim (W.act a).ker := by
  have := dim_map (W.act a) ⊤
  simp only [Submodule.map_top, dim_top, top_inf_eq] at this
  rw [corank, this]; ring

theorem corank_of_onto (g : B.M →ₗ[V.R] Q.M) (s : Function.Surjective g) (c : ∀ a x, g (B.act a x) = Q.act a (g x)) (a) :
    Q.corank a = B.len - B.dim (g.ker ⊔ B.im a) := by
  have e : Q.im a = (B.im a).map g := by ext x; simp [s.exists, c]
  have t := dim_map g ⊤
  simp only [Submodule.map_top, LinearMap.range_eq_top.2 s, dim_top, top_inf_eq] at t
  rw [corank, ← im, e, dim_map, t, dim_sup, inf_comm]; ring

def Stable (K : Submodule V.R W.M) : Prop := ∀ a, ∀ x ∈ K, W.act a x ∈ K

variable {W} {K K' K'' : Submodule V.R W.M}

theorem act_comm {a b : Λ} (c : Commute a b) (x) : W.act a (W.act b x) = W.act b (W.act a x) := LinearMap.congr_fun (c.map W.act) x

theorem Stable.im (c : ∀ b, Commute a b) : W.Stable (W.im a) := by rintro b _ ⟨x, rfl⟩; exact ⟨_, act_comm (c b) x⟩

abbrev Stable.sub (h : W.Stable K) : Mod Λ V where
  M := K
  finite := W.dim_ne K
  act := { toFun a := (W.act a).restrict (h a), map_one' := by ext; simp, map_mul' _ _ := by ext; simp
           map_zero' := by ext; simp, map_add' _ _ := by ext; simp }

abbrev Stable.quot (h : W.Stable K) : Mod Λ V where
  M := W.M ⧸ K
  finite := ne_top_of_le_ne_top W.finite (moduleLength_quotient_le K)
  act := { toFun a := K.mapQ K (W.act a) (h a), map_one' := by ext; simp, map_mul' _ _ := by ext; simp
           map_zero' := by ext; simp, map_add' _ _ := by ext; simp }

variable (W K K') in
structure Piece (X : Mod Λ V) : Prop where
  lo : W.Stable K
  hi : W.Stable K'
  le : K ≤ K'
  zero (a : Λ) : W.act a = 0 → X.act a = 0
  corank (a : Λ) : X.corank a = W.dim K' - W.dim (K ⊔ K'.map (W.act a))

theorem Stable.within (h : W.Stable K) (k : W.Stable K') : k.sub.Stable (K.comap K'.subtype) := fun a _ => h a _

end Mod

namespace IsGauge
variable {C : ℝ} {μ : ∀ ⦃V⦄, Mod Λ V → ℝ} (h : IsGauge Z C μ) {W A B Q : Mod Λ V} {K K' K'' : Submodule V.R W.M}
include h

theorem smul {W' : Mod Λ V'} (l : W.Lies Z) (l' : W'.Lies Z) {s : ℝ} (pos : 0 < s) (e : ∀ a, W.corank a = s * W'.corank a) : μ W = s * μ W' := by
  rw [h.linear l l' l' (half_pos pos) (half_pos pos) fun a => by rw [e]; ring]; ring

theorem congr {W' : Mod Λ V'} (l : W.Lies Z) (l' : W'.Lies Z) (e : ∀ a, W.corank a = W'.corank a) : μ W = μ W' := by
  simpa using h.smul l l' one_pos (by simpa)

end IsGauge
end FormsAsCovers.Bound.Flat

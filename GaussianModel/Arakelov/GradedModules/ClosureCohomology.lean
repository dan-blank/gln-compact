import GaussianModel.Arakelov.GradedModules.Sieves

noncomputable section
namespace Arakelov.Layers.Inner
open Finset Function Arakelov.Graded Arakelov.Graded.Mod Arakelov.Graded.Axes
open QuaternionForms (Gauge)
open scoped ENNReal
variable {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {r c k m : ℕ} {x : 𝒜.Axes r} {d p h t : ℤ} {a b : G}
  {T U V N : 𝒜.Mod Λ} {P X : 𝒜.Mod ℤ}

attribute [local instance 10] AddCommGroup.toIntModule

theorem exists_deep (u : P.Regular x (x.above p)) (d : ℤ) :
    ∃ (K : 𝒜.Mod ℤ) (κ : P.Hom K), K.Regular x (x.above d) ∧ ∀ a ∈ x.above p, Injective (κ a) := by
  obtain ⟨n, pos, l⟩ : ∃ n : ℕ, 0 < n ∧ p ≤ d + n := ⟨(p - d).toNat + 1, by omega⟩
  exact ⟨(x.term n P 1).mod, Sub.lift _ (x.raise n P) fun _ z => (raise_mem z).1, regular_term u fun _ j => climb j n (by module),
    fun _ j _ _ e => injective_raise u pos (fun q _ => climb j q) (congrArg Subtype.val e)⟩

theorem short_quot (φ : T.Hom U) (i : Injective (φ a)) : Short φ φ.range.proj a := ⟨i, LinearMap.exact_map_mkQ_range _, Submodule.mkQ_surjective _⟩

namespace Zone
variable (Z : Zone x c d p h t)
include Z

theorem regular_free {q} (i : a ∈ x.window q (p - c)) : (𝒜.self.twist (-a)).Regular x (x.above p) :=
  Z.out.choose_spec.1.regular.twist fun b j => by
    convert x.cone.add_mem j i.2 using 0; rw [above, Set.mem_ofPred_eq]; congr! 1; module

theorem onto (ι : P.Hom X) (u : P.Regular x (x.above p)) (v : X.Regular x (x.above p)) (o : ∀ a ∈ x.above h, Surjective (ι a)) (l : p - d < m)
    (i : a ∈ x.above d) {z} (cy : z ∈ x.cycles m X 2 a) : ∃ y ∈ x.cycles m P 2 a, ∃ w ∈ x.term m X 1 a, x.chainMap m ι a y + x.diff m X a w = z := by
  obtain ⟨_, n, H, _⟩ := Z
  obtain ⟨K, κ, k, inj⟩ := exists_deep u d
  let ℓ := ι.prod κ
  have s {b} (j) := short_quot ℓ fun _ _ e => inj b j (congrArg Prod.snd e)
  have R := Regular.right (fun _ j V => s (climb j #V)) u (v.prod (k.mono fun _ j => climb j 0))
  have := H.quot (m := n) (h := h) (ℓ.range.proj.comp (.prod 0 (.id K))) k (R.mono fun _ j => climb j 0) fun b j => by
    rintro ⟨z, w⟩
    obtain ⟨z, rfl⟩ := o b j z
    exact ⟨w - κ b z, ((Submodule.Quotient.eq (ℓ.range b) (x := (ι b z, w)) (y := (0, w - κ b z))).2 ⟨z, Prod.ext (sub_zero _).symm (sub_sub_cancel ..).symm⟩).symm⟩
  have van := (Vanishes.congr (k := 1) (m := m) (x.toCycles n _) fun q o _ => have := Nat.le_mul_of_pos_left m o
    bijective_toCycles R (by unfold slack at *; omega) (climb i (q * m : ℕ) (by module))).2 (vanishes (a := a) this (by omega) fun q _ => climb i q)
  obtain ⟨y, cy, w, t, e⟩ := van.middle (fun q o => have := Nat.le_mul_of_pos_left m o; s (climb i (q * m : ℕ) (by module))) (chainMap_cycles (.prod (.id X) 0) cy)
  refine ⟨y, cy, _, chainMap_mem .fst t, ?_⟩
  rw [diff_chainMap]; exact congrArg (x.chainMap m .fst a) (add_eq_of_eq_sub e)

theorem injective_raise {q} (pos : 0 < m) (i : a ∈ x.window q (t - c - (r + 1) * m)) : Injective (x.raise m (T.cofree (x.above t)) a) := by
  refine (injective_iff_map_eq_zero _).2 fun z e => ((T.cofree _).act_one a z).symm.trans ?_
  refine eq_zero_of_raise (p := t - (r + 1) * m) (span (T.cofree _).forget z) (Z.out.choose_spec.1.regular.twist fun b j => ?_) pos (by omega)
    (fun b f => ((x.raise m _).comm ..).trans (by rw [e, map_zero])) ⟨1, cast 𝒜.one_mem⟩
  convert x.cone.add_mem j i.2 using 0; rw [above, Set.mem_ofPred_eq]; congr! 1; module

end Zone

namespace Sieve

def closure (s : ∀ ⦃P : 𝒜.Mod ℤ⦄, P.Hom V.forget → Prop) : Sieve x p h V := inter {C | ∀ P (ψ : Hom P _), s ψ → C.has ψ}

theorem has_closure {s} {ψ : P.Hom V.forget} (u : P.Regular x (x.above p)) : s ψ → (closure s : Sieve x p h V).has ψ := fun k => ⟨u, fun _ m => m _ _ k⟩

instance : Min (Sieve x p h V) := ⟨fun C D => inter {C, D}⟩

theorem closure_onto (Z : Zone x c d p h t) {s} (C : Sieve x p h (T.cofree (x.above t))) (e : C = closure s) (f : N.Hom _)
    (thru : ∀ P (ψ : Hom P _), s ψ → P.Regular x (x.above p) ∧ ∃ g, f.forget.comp g = ψ) (l : p - d < m) (i : a ∈ x.window d (h - c - (r + 1) * m))
    {v} (cy : v ∈ x.cycles m C.image.mod 2 a) :
    ∃ y ∈ x.cycles m N 2 a, ∃ w ∈ x.term m C.image.mod 1 a, x.chainMap m f a y = x.chainMap m C.image.incl a (v - x.diff m _ a w) := by
  let ι := x.chainMap m C.image.incl a
  let S := (x.cycles m N 2 a).map (x.chainMap m f a) ⊔ (x.term m C.image.mod 1 a).map (ι ∘ₗ x.diff m _ a)
  let D : Sieve x p h (T.cofree (x.above t)) :=
    { has {P} ψ := C.has ψ ∧ ∀ z ∈ x.cycles m P 2 a, x.chainMap m ψ a z ∈ S
      regular k := C.regular k.1
      zero u := ⟨C.zero u, fun _ _ => S.zero_mem⟩
      add k j := ⟨C.add k.1 j.1, fun z c => S.add_mem (k.2 z c) (j.2 z c)⟩
      smul t k e := ⟨C.smul t k.1 e, fun z c => by convert S.smul_mem t (k.2 z c) using 1; exact funext fun V => e _ (z V)⟩
      comp ι u k := ⟨C.comp ι u k.1, fun _ c => k.2 _ (chainMap_cycles ι c)⟩
      quot {_ _ θ} j u o k := ⟨C.quot j u o k.1, fun z c => by
        obtain ⟨y, c', w, t, rfl⟩ := Z.onto j (C.regular k.1) u o l i.1 c
        have has := C.quot j u o k.1
        rw [map_add]
        exact S.add_mem (k.2 y c') (Submodule.mem_sup_right ⟨_, chainMap_mem (C.toImage has) t, congrArg ι (diff_chainMap (C.toImage has) w)⟩)⟩ }
  have le : C ≤ D := e.le.trans <| inter_le fun P ψ k => by
    obtain ⟨u, g, rfl⟩ := thru P ψ k
    exact ⟨e.ge (has_closure u k), fun z c => Submodule.mem_sup_left ⟨_, chainMap_cycles g c, rfl⟩⟩
  obtain ⟨X, θ, has, z, c, q⟩ := C.lift_cycles Z (by have := Z.le; omega) i cy
  obtain ⟨_, ⟨y, c, rfl⟩, _, ⟨w, t, rfl⟩, k⟩ := Submodule.mem_sup.1 ((le has).2 z c)
  exact ⟨y, c, w, t, by rw [map_sub, ← q]; exact eq_sub_of_add_eq k⟩

end Sieve

variable (x p h t T) in
abbrev whole : Sieve x p h (T.cofree (x.above t)) := .within x p h (T.toCofree _).range

theorem has_span (Z : Zone x c d p h t) {q} (i : a ∈ x.window q (p - c)) (z : T a) : (whole x p h t T).has ((T.toCofree _).forget.comp (T.forget.span z)) :=
  ⟨Z.regular_free i, fun _ _ _ => ⟨_, rfl⟩⟩

variable (μ : Gauge Λ) {ε : ℝ≥0∞}

theorem ker_toCofree_le (i : a ∈ x.above (t - m)) : (T.toCofree (x.above t) a).ker ≤ (x.raise m T a).ker := fun z e =>
  term_ext (raise_mem z).1 (zero_mem _) fun j => (raise_single ..).trans (DFunLike.congr_fun (congrFun e ⟨_, climb i m⟩) ⟨_, x.pow_mem j m⟩)

theorem top_le_homology (I : T.Sub) (top : I (a + r • m • x.unit) = ⊤) (e : a + (r + 1) • m • x.unit = b) :
    μ ⊤ (I b) ≤ μ (x.diff m T a).ker (x.diff m T a).range := by
  obtain rfl : b = x.jump m a univ := by simp [← e]
  refine μ.le_of_map (.single Λ (T <| x.jump m a ·) univ) (fun z _ => eq_zero_of_mem (diff_mem (k := r + 1) fun V n =>
    Pi.single_eq_of_ne (by rintro rfl; simp at n) _).1 (by simp)) fun z _ ⟨y, k⟩ => ?_
  rw [← (congrFun k univ).trans (Pi.single_eq_same ..), diff_apply]
  exact sum_mem fun j _ => zsmul_mem (I.mem _ _ ((show I (x.jump m a (univ.erase j)) = ⊤ by rwa [jump, show #_ = r by simp]).ge trivial)) _

end Arakelov.Layers.Inner

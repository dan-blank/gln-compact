import GaussianModel.MaassForms.AnchoredMultipliers.Defs
import GaussianModel.Foundations.Classes.Transport

noncomputable section
namespace Maass.Anchored
open GaussianFoundations GaussianFoundations.Galois Lin.Sub

variable {Ω : Lin} [Tensor Ω] {V ι κ : Type} [Finite ι] [Finite κ] {kind : V → Bool}

variable (Ω) in
structure Gauge where
  Dom : Class Ω
  Const : SubField Ω
  rich : Const.Rich
  toFun {ι : Type} [Finite ι] : Ω.Sub ι → ℝ
  dom_of_const {ι : Type} [Finite ι] {X : Ω.Sub ι} : Const X → Dom X
  const {ι : Type} [Finite ι] {X : Ω.Sub ι} : Const X → toFun X = 0
  nonneg {ι : Type} [Finite ι] {X : Ω.Sub ι} : Dom X → 0 ≤ toFun X
  prod {ι κ : Type} [Finite ι] [Finite κ] {X : Ω.Sub ι} {Y : Ω.Sub κ} : Dom X → Dom Y → toFun (X.prod Y) = toFun X + toFun Y
  exact {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : Ω.Sub ι} : Dom X → toFun (X ⊓ ker f) + toFun (X.map f) ≤ toFun X
  layer {ι : Type} [Finite ι] {Y' Y : Ω.Sub ι} {Q : Ω.Sub Unit} : Const Q → Indep Y' Q → Indep Y Q → Y' ≤ Y → Dom Y' → Dom Y →
    toFun (Y' ⊔ Y ⊓ Q.pow ι) = toFun Y' + rk Q * (toFun Y - toFun Y')
  dom_perm {ι : Type} [Finite ι] (g) {X : Ω.Sub ι} : Dom X → Dom (perm g X)
  map_perm {ι : Type} [Finite ι] (g) {X : Ω.Sub ι} : Dom X → toFun (perm g X) = toFun X

instance : CoeFun (Gauge Ω) fun _ => ∀ {ι : Type} [Finite ι], Ω.Sub ι → ℝ := ⟨@Gauge.toFun _ _⟩

namespace Gauge
variable (h : Gauge Ω) {X Y : Ω.Sub ι}

@[simp] theorem map_top : h (⊤ : Ω.Sub ι) = 0 := h.const (Class.top _)

@[simp] theorem map_bot : h (⊥ : Ω.Sub ι) = 0 := h.const (Class.bot _)

theorem map_le (f : Mat ι κ) (x : h.Dom X) : h (X.map f) ≤ h X := by
  linarith [h.exact f x, h.nonneg (X := X ⊓ ker f) (by in_class)]

theorem comap_le (f : Mat κ ι) (x : h.Dom X) : h (X.comap f) ≤ h X := by
  let Z := (⊤ : Ω.Sub κ).prod X; let g : Mat (κ ⊕ ι) ι := f.comp .fst - .snd
  have z : h.Dom Z := Class.prod _ (Class.top _) x
  have e : X.comap f = (Z ⊓ ker g).map .fst := by
    ext y; rw [mem_map_fst]; change _ ↔ ∃ z, ((⊤ : Ω.Sub κ).prod X ⊓ relOfMat f).Rel y z; simp
  have := h.prod (Class.top (ι := κ) _) x
  rw [e]; linarith [h.map_le .fst (X := Z ⊓ ker g) (by in_class), h.exact g z, h.nonneg (X := Z.map g) (by in_class), h.map_top (ι := κ)]

theorem reindex (e : ι ≃ κ) (x : h.Dom X) : h (X.reindex e) = h X := by
  refine (h.comap_le _ x).antisymm ?_
  refine le_of_eq_of_le (congrArg _ ?_) (h.comap_le (.pull e.symm) (Class.reindex _ (e := e) x)); ext; simp

variable {f : Ω.Map ι κ}

end Gauge

namespace Geometry
variable (𝔊 : Geometry Ω kind) {ζ : V → ℝ} {X : Ω.Sub ι} {A : Set V}

def FiniteHeightAlong (A : Set V) : Class Ω where
  Mem X := ∀ v ∈ A, 𝔊.Bdl v X
  top _ _ := Class.top _
  inf h h' v m := Class.inf _ (h v m) (h' v m)
  map h v m := Class.map _ (h v m)
  comap h v m := Class.comap _ (h v m)

theorem form_layer {Y' Y : Ω.Sub ι} {Q : Ω.Sub Unit} (s : Short ζ) (i' : Indep Y' Q) (i : Indep Y Q) (l : Y' ≤ Y)
    (b : ∀ v, ζ v ≠ 0 → 𝔊.Bdl v Y' ∧ 𝔊.Bdl v Y ∧ 𝔊.Bdl v Q) :
    𝔊.form (Y' ⊔ Y ⊓ Q.pow ι) ζ = 𝔊.form Y' ζ + rk Q * (𝔊.form Y ζ - 𝔊.form Y' ζ) + (rk Y - rk Y') * 𝔊.form Q ζ := by
  obtain ⟨S, o, q⟩ := Indep.exists_common (X := ![Y', Y]) (Y := fun _ : Unit => Q) (by simp [Fin.forall_fin_two, *])
  have o₀ : On S Y' := o 0; have o₁ : On S Y := o 1
  have k := 𝔊.form_sup_tens s o₀ o₁ (q ()) (Class.top _) l le_top (by simp +contextual [b])
  rw [𝔊.form_tens s o₀ (q ()) (by simp +contextual [b]), 𝔊.form_tens s o₁ (q ()) (by simp +contextual [b]),
    𝔊.form_tens s o₀ (Class.top _) (by simp +contextual [b]), 𝔊.form_of_dep s (Class.top (ι := Unit) _)] at k
  have le {ι κ : Type} [Finite ι] [Finite κ] (e : ι ≃ κ) {X : Ω.Sub ι} (x : 𝔊.FiniteHeightAlong {v | ζ v ≠ 0} X) : 𝔊.form (X.reindex e) ζ ≤ 𝔊.form X ζ := by
    rw [reindex_eq_map]
    linarith [𝔊.form_exact (.pull e.symm) s x, 𝔊.form_nonneg s (show 𝔊.FiniteHeightAlong {v | ζ v ≠ 0} (X ⊓ ker (.pull e.symm)) by in_class)]
  have z : 𝔊.FiniteHeightAlong {v | ζ v ≠ 0} (Y' ⊔ Y ⊓ Q.pow ι) := fun v n => by obtain ⟨_, _, _⟩ := b v n; in_class
  have e : Y'.tens ⊤ ⊔ Y.tens Q = (Y' ⊔ Y ⊓ Q.pow ι).reindex (Equiv.prodPUnit ι).symm := by
    rw [reindex_eq_map, Lin.Sub.map_sup, ← reindex_eq_map, ← reindex_eq_map]
    congr 1 <;> ext <;> simp [Unique.forall_iff]
  have h₁ := le (Equiv.prodPUnit ι).symm z; have h₂ := le (Equiv.prodPUnit ι) (Class.reindex _ (e := (Equiv.prodPUnit ι).symm) z)
  rw [show ∀ Z : Ω.Sub ι, (Z.reindex (Equiv.prodPUnit ι).symm).reindex (Equiv.prodPUnit ι) = Z from fun Z => by ext; simp] at h₂
  rw [e, rk_top] at k; simp only [Nat.card_unique, Nat.cast_one] at k; linarith

def along (ζ : V → ℝ) (s : Short ζ) : Gauge Ω where
  Dom := 𝔊.FiniteHeightAlong {v | ζ v ≠ 0}
  Const := 𝔊.Dep {v | ζ v = 0}
  rich := 𝔊.rich _
  toFun X := 𝔊.form X ζ
  dom_of_const c _ n := 𝔊.finiteHeight_of_dependsOn (𝔊.dep_mono (by simpa using n) c)
  const := 𝔊.form_of_dep s
  nonneg := 𝔊.form_nonneg s
  prod x y := 𝔊.form_prod s fun v n => ⟨x v n, y v n⟩
  exact f _ := 𝔊.form_exact f s
  layer c i' i l y' y := by
    rw [𝔊.form_layer s i' i l fun v n => ⟨y' v n, y v n, 𝔊.finiteHeight_of_dependsOn (𝔊.dep_mono (by simpa using n) c)⟩, 𝔊.form_of_dep s c]; ring
  dom_perm g _ x v n := 𝔊.bdl_perm g (x v n)
  map_perm g _ := 𝔊.form_perm g s

@[simp] theorem along_apply (s) : 𝔊.along ζ s X = 𝔊.form X ζ := rfl

theorem const_along {s} (x : 𝔊.Dep A X) (z : ∀ v ∈ A, ζ v = 0) : (𝔊.along ζ s).Const X := 𝔊.dep_mono z x

variable [DecidableEq V] {v w : V} {s : ℝ}

theorem dom_two {a b : ℝ} {s} (e : ζ = a • axis v + b • axis w) (x : 𝔊.FiniteHeightAlong {v, w} X) : (𝔊.along ζ s).Dom X :=
  fun u n => x u (by by_contra m; simp_all)

theorem const_two {a b : ℝ} {s} (e : ζ = a • axis v + b • axis w) (x : 𝔊.Dep {v, w}ᶜ X) : (𝔊.along ζ s).Const X :=
  𝔊.const_along x (by simp +contextual [e])

def plane (v w : V) (s : ℝ) (l : |s| ≤ 1) : Gauge Ω :=
  let p := 𝔊.along _ (short_add v w); let m := 𝔊.along _ (short_sub v w)
  have e₁ : axis v + axis w = (1 : ℝ) • axis v + (1 : ℝ) • axis w := by simp
  have e₂ : axis v - axis w = (1 : ℝ) • axis v + (-1 : ℝ) • axis w := by simp [sub_eq_add_neg]
  have e {ι : Type} [Finite ι] (X : Ω.Sub ι) : pairing (𝔊.form X) v w s = (1 + s) / 2 * p X + (1 - s) / 2 * m X := pairing_eq ..
  have a : 0 ≤ (1 + s) / 2 := by linarith [(abs_le.1 l).1]
  have b : 0 ≤ (1 - s) / 2 := by linarith [(abs_le.1 l).2]
  { Dom := 𝔊.FiniteHeightAlong {v, w}
    Const := 𝔊.Dep {v, w}ᶜ
    rich := 𝔊.rich _
    toFun X := pairing (𝔊.form X) v w s
    dom_of_const c _ n := 𝔊.finiteHeight_of_dependsOn (𝔊.dep_mono (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 n)) c)
    const c := by rw [e, p.const (𝔊.const_two e₁ c), m.const (𝔊.const_two e₂ c)]; ring
    nonneg x := by have := p.nonneg (𝔊.dom_two e₁ x); have := m.nonneg (𝔊.dom_two e₂ x); rw [e]; positivity
    prod x y := by simp only [e]; rw [p.prod (𝔊.dom_two e₁ x) (𝔊.dom_two e₁ y), m.prod (𝔊.dom_two e₂ x) (𝔊.dom_two e₂ y)]; ring
    exact f _ x := by
      simp only [e]
      linarith [mul_le_mul_of_nonneg_left (p.exact f (𝔊.dom_two e₁ x)) a, mul_le_mul_of_nonneg_left (m.exact f (𝔊.dom_two e₂ x)) b]
    layer c i' i l x y := by
      simp only [e]
      rw [p.layer (𝔊.const_two e₁ c) i' i l (𝔊.dom_two e₁ x) (𝔊.dom_two e₁ y), m.layer (𝔊.const_two e₂ c) i' i l (𝔊.dom_two e₂ x) (𝔊.dom_two e₂ y)]; ring
    dom_perm g _ x v n := 𝔊.bdl_perm g (x v n)
    map_perm g _ x := by simp only [e]; rw [p.map_perm g (𝔊.dom_two e₁ x), m.map_perm g (𝔊.dom_two e₂ x)] }

@[simp] theorem plane_apply (l) : 𝔊.plane v w s l X = pairing (𝔊.form X) v w s := rfl

end Geometry
end Maass.Anchored

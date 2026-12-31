import GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.ChainRule

noncomputable section

namespace FormsAsCovers.Infinity.Norm

open Tests Sheaves Filter Topology

variable {P J : Type} {Y : Space P}

structure Line (F : Setup Y) where
  g : F.coords
  nonneg (p) : 0 ≤ g.1 p
  le_one (p) : g.1 p ≤ 1
  flat : Y.FlatOn {p | 0 < F.z p ∧ 0 < g.1 p ∧ g.1 p < 1} (F.z * g.1)

theorem Setup.near_mono {F : Setup Y} {Z W : P → ℝ} (h : W ≤ Z) (l) : F.near W l ≤ F.near Z l :=
  fun _ ⟨E, d, e, k⟩ => ⟨E, d, e, fun p a b => k p a (b.trans_le (h p))⟩

theorem Setup.Semi.mono {F : Setup Y} {l l' u} (h : F.Semi l u) (le : l' ≤ l) : F.Semi l' u := fun ε e => (h ε e).imp fun _ => .imp_left (le ·)

namespace Line

variable {F : Setup Y} (L : Line F) (Z : P → ℝ) (T : Sheaves P)

def inner : P → ℝ := Z ⊓ (F.z * (1 - L.g.1))

def outer : P → ℝ := Z ⊓ (F.z * L.g.1)

structure Glues (s t : T.Ob → ℝ) : Prop where
  additive : T.Additive (T.LiesOn Z) t
  inner {M} : T.LiesOn (L.inner Z) M → t M = s M
  outer {M} : T.LiesOn (L.outer Z) M → t M = 0

def Divides (ζ : J → Poly P) : Prop :=
  ∀ W ≤ Z, ∀ U : Ultrafilter P, (∀ᶠ p in U, 0 < W p) → F.co (F.near W U) L.g = 0 → HasSum (fun j => F.cls (F.near W U) (ζ j)) 0

variable {L Z T} {W : P → ℝ} {ζ : J → Poly P} {c : J → ℝ} {s t s' t' : T.Ob → ℝ}

theorem Glues.mono (h : L.Glues Z T s t) (le : W ≤ Z) : L.Glues W T s t :=
  ⟨h.1.mono fun _ m => m.mono fun p _ => le p, fun m => h.2 (m.mono fun p _ => inf_le_inf_right _ (le p)),
    fun m => h.3 (m.mono fun p _ => inf_le_inf_right _ (le p))⟩

theorem Glues.add (h : L.Glues Z T s t) (k : L.Glues Z T s' t') : L.Glues Z T (s + s') (t + t') :=
  ⟨h.1.add k.1, fun m => by simp [h.2 m, k.2 m], fun m => by simp [h.3 m, k.3 m]⟩

theorem Glues.smul (h : L.Glues Z T s t) (c : ℝ) : L.Glues Z T (c • s) (c • t) := ⟨h.1.smul c, fun m => by simp [h.2 m], fun m => by simp [h.3 m]⟩

variable (L)

theorem exists_cover (le : Z ≤ F.z) : ∃ E : Bool → P → ℝ, (∀ i, E i ∈ Y.Div) ∧ (∀ p, 0 < Z p → ∃ i, Z p ≤ 2 * E i p) ∧
    L.inner Z = Z ⊓ E false ∧ L.outer Z = Z ⊓ E true := by
  refine ⟨fun i => F.z * (bif i then L.g else 1 - L.g).1, fun i => Setup.tame_div (bif i then L.g else 1 - L.g).2.one, fun p _ => ?_, rfl, rfl⟩
  by_contra! h
  have a := h false; have b := h true
  simp at a b
  linarith [le p]

variable {L}

end Line

end FormsAsCovers.Infinity.Norm

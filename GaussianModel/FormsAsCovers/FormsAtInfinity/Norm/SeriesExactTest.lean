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

def Divides (ζ : J → Poly P) : Prop :=
  ∀ W ≤ Z, ∀ U : Ultrafilter P, (∀ᶠ p in U, 0 < W p) → F.co (F.near W U) L.g = 0 → HasSum (fun j => F.cls (F.near W U) (ζ j)) 0

variable {L Z T} {W : P → ℝ} {ζ : J → Poly P} {c : J → ℝ} {s t s' t' : T.Ob → ℝ}

variable (L)

variable {L}

end Line

end FormsAsCovers.Infinity.Norm

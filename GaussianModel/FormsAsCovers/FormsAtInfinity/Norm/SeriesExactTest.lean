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

end FormsAsCovers.Infinity.Norm

import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Tiles.Defs

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open QuaternionForms Submodule
open Finset (range sum_le_sum sum_add_distrib sum_range_succ)
open scoped ENNReal NNReal

variable {R N : Type} [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R) {X Y Z : Submodule R N}

theorem gauge_split (X) (l : Y ≤ Z) : G X Y = G (X ⊓ Z) Y + G X Z := by
  nth_rw 1 [← sup_eq_right.2 (inf_le_left : X ⊓ Z ≤ X), G.sup_left]
  exact congrArg _ (((G.anti_right le_sup_left).trans_eq (by rw [G.self_inf])).antisymm (G.anti_right (sup_le inf_le_right l)))

theorem exists_stage {Z : ℕ → Submodule R N} (mono : Monotone Z) (fin : G X (Z 0) ≠ ∞) {r} (l : G X (⨆ n, Z n) < r) : ∃ n, G X (Z n) < r := by
  by_contra! bad
  have : G (X ⊓ ⨆ n, Z n) (Z 0) ≤ ⨆ n, G (X ⊓ Z n) (Z 0) := G.le_of_fg fun W le fg => by
    obtain ⟨_, ⟨n, rfl⟩, m⟩ := (fg_iff_compact W).1 fg (.range Z) _ (Set.range_nonempty Z) (directedOn_range.2 mono.directed_le) isLUB_iSup (le.trans inf_le_right)
    exact le_iSup_of_le n (G.mono_left (le_inf (le.trans inf_le_left) m))
  refine (ENNReal.add_lt_add_left (ne_top_of_le_ne_top fin (G.mono_left inf_le_left)) l).not_ge (le_of_le_of_eq ?_ (gauge_split G X (le_iSup Z 0)))
  grw [this, ENNReal.iSup_add]
  exact iSup_le fun n => by grw [bad n, ← gauge_split G X (mono n.zero_le)]

variable (N) in
structure Chain where
  V : ℕ → Submodule R N
  (x ξ : Module.End R N)
  j : ℕ
  mono : Monotone V
  injective : Function.Injective x
  comm : Commute x ξ
  lower (s) : (V (s + j)).map x ≤ V s
  raise (s) : (V s).map ξ ≤ V (s + 1)
  divide (s t) : G (V (s + t)) (V s ⊔ (V t).map (ξ ^ s)) = 0
  finite (s) : G (V s) ((V (s + j)).map x) ≠ ∞

namespace Chain
variable {G} (c : Chain N G) {a b s t : ℕ}

def hi : Submodule R N := ⨆ s, c.V s

def deep (a s : ℕ) : Submodule R N := (c.V (s + c.j * a)).map (c.x ^ a)

def rel (a b : ℕ) : Submodule R N := c.hi.map (c.x ^ a) ⊔ c.hi.map (c.ξ ^ b)

theorem map_map (f g : Module.End R N) : (X.map g).map f = X.map (f * g) := (map_comp ..).symm

end FormsAsCovers.Summit.Far.Long.Chain
